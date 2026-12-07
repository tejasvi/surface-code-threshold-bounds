/* REDACTED_NAME ndkw_skew3r.c, item-5 revision: a drop-in for code_r2's ndkw_skew3r.c (REDACTED_NAME's copy of REDACTED_NAME's cskew3 kernel
 * with the rvals output; same exported names nd_skew3r / ndkw_skew3r_params, same arguments, same build line) with
 * data-movement changes only.  Every floating-point operation, its operands and its order are those of the code_r2
 * file, so the outputs (vals, rvals) are meant to be bit-identical; the changes (on by default; -DNO_OPT5 builds the old
 * data movement) are:
 *   OPT_RUNS    the extend-add of a child's Schur complement into its parent's front and the gather of a child's Z_UU
 *               from its parent's Z walk the runs of consecutive positions in the child's update index (ascending by
 *               construction) and move contiguous segments: each front element still receives the same single
 *               addition (or copy) from each child, children in the same order;
 *   OPT_MEMSET  a front is zeroed only on and above its diagonal, the part that is read (assembly, extend-add, K_FF
 *               mirror source, K_FU, the U x U block added in S including its diagonal);
 *   OPT_MIRROR8 mirrors (lower = -upper, zero diagonal) are done by 8 x 8 AVX-512 transposes off the diagonal tiles.
 * PROF (profiling build): prof_acc[pass*32 + class*8 + slot], slots 0 dgemm, 1 inverse, 2 extend-add (forward) or
 * Z_UU gather (backward), 3 mirrors, 4 front zeroing and assembly (forward), 7 node total; class by front size n:
 * <=128, <=512, <=2048, >2048.
 * REDACTED_NAME D+E draft (speedup #2, 6 Nov 2026; for REDACTED_NAME's review), on top of item 5: storage between the passes only,
 * every floating-point operation unchanged (-DNO_DE builds the item-5 storage):
 *   D  an internal node keeps K_FF^{-1} as its packed upper triangle (row r: columns r .. f-1); the backward pass reads
 *      only that triangle (the C operand of upper_prod is read on and above the diagonal);
 *   E  a leaf keeps neither INV nor X; the backward pass rebuilds them with the forward calls on the same inputs (front
 *      assembly, mirror, inv_skew, dgemm), which give the same bytes, into scratch buffers.
 * Build: gcc -O3 -march=x86-64-v4 -shared -fPIC -o libndkw_skew3r.so ndkw_skew3r.c   (-DPROF: profiling build) */
#ifndef NO_DE
#define OPT_DE
#endif
#ifndef NO_OPT5
#define OPT_RUNS
#define OPT_MEMSET
#define OPT_MIRROR8
#endif
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef OPT_MIRROR8
#include <immintrin.h>
#endif
#ifdef PROF
#include <time.h>
double prof_acc[64];
static int cur = 0;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int cls_of(int64_t n) { return n <= 128 ? 0 : n <= 512 ? 1 : n <= 2048 ? 2 : 3; }
#define PT0 double _t0 = now()
#define PADD(k) prof_acc[cur + (k)] += now() - _t0
#define PSET(base, n) cur = (base) + cls_of(n) * 8
#define PNODE0 double _tn = now()
#define PNODE1 prof_acc[cur + 7] += now() - _tn
#else
#define PT0
#define PADD(k)
#define PSET(base, n)
#define PNODE0
#define PNODE1
#endif

typedef int64_t i64;
typedef void (*dgemm_t)(int order, int ta, int tb, i64 M, i64 N, i64 K, double alpha, const double *A, i64 lda,
                        const double *B, i64 ldb, double beta, double *C, i64 ldc);
typedef void (*getrf_t)(i64 *M, i64 *N, double *A, i64 *LDA, i64 *IPIV, i64 *INFO);
typedef void (*getri_t)(i64 *N, double *A, i64 *LDA, i64 *IPIV, double *WORK, i64 *LWORK, i64 *INFO);
enum { RowMajor = 101, NoTrans = 111, Trans = 112 };
static i64 BLOCK_MIN = 192, NBLK = 8, FSMALL = 96, TILE = 32;

void ndkw_skew3r_params(i64 block_min, i64 nblk, i64 fsmall) { BLOCK_MIN = block_min; NBLK = nblk; FSMALL = fsmall; }

static void mm(dgemm_t g, int ta, int tb, i64 M, i64 N, i64 K, double alpha, const double *A, i64 lda, const double *B,
               i64 ldb, double *C, i64 ldc)
{
    if (M == 0 || N == 0) return;
    if (K == 0) {
        for (i64 i = 0; i < M; i++) memset(C + i * ldc, 0, (size_t)N * sizeof(double));
        return;
    }
    PT0;
    g(RowMajor, ta, tb, M, N, K, alpha, A, lda, B, ldb, 0.0, C, ldc);
    PADD(0);
}

/* upper triangle (diagonal blocks computed in full) of out (m x m, ld lo) = C (upper, ld lc) + op(A) op(B) */
static void upper_prod(dgemm_t g, int ta, const double *A, i64 lda, int tb, const double *B, i64 ldb, i64 m, i64 k,
                       const double *C, i64 lc, double *out, i64 lo)
{
    if (m == 0) return;
    i64 nb = (m < BLOCK_MIN || NBLK <= 1) ? 1 : NBLK;
    for (i64 jb = 0; jb < nb; jb++) {
        i64 c0 = m * jb / nb, c1 = m * (jb + 1) / nb;
        if (c1 == c0) continue;
        const double *Bp = (tb == NoTrans) ? B + c0 : B + c0 * ldb;
        mm(g, ta, tb, c1, c1 - c0, k, 1.0, A, lda, Bp, ldb, out + c0, lo);
        if (C) for (i64 i = 0; i < c1; i++) for (i64 j = (i > c0 ? i : c0); j < c1; j++) out[i * lo + j] += C[i * lc + j];
    }
}

#ifdef OPT_MIRROR8
/* dst rows r (8) = -(src column r) for an 8 x 8 tile: dst[r][c] = -src[c][r] */
static inline void neg_tr8(const double *src, i64 ls, double *dst, i64 ld)
{
    const __m512d sg = _mm512_set1_pd(-0.0);   /* exact negation: flip the sign bit, as unary minus */
    __m512d r0 = _mm512_loadu_pd(src), r1 = _mm512_loadu_pd(src + ls), r2 = _mm512_loadu_pd(src + 2 * ls);
    __m512d r3 = _mm512_loadu_pd(src + 3 * ls), r4 = _mm512_loadu_pd(src + 4 * ls), r5 = _mm512_loadu_pd(src + 5 * ls);
    __m512d r6 = _mm512_loadu_pd(src + 6 * ls), r7 = _mm512_loadu_pd(src + 7 * ls);
    __m512d t0 = _mm512_unpacklo_pd(r0, r1), t1 = _mm512_unpackhi_pd(r0, r1);
    __m512d t2 = _mm512_unpacklo_pd(r2, r3), t3 = _mm512_unpackhi_pd(r2, r3);
    __m512d t4 = _mm512_unpacklo_pd(r4, r5), t5 = _mm512_unpackhi_pd(r4, r5);
    __m512d t6 = _mm512_unpacklo_pd(r6, r7), t7 = _mm512_unpackhi_pd(r6, r7);
    __m512d u0 = _mm512_shuffle_f64x2(t0, t2, 0x88), u1 = _mm512_shuffle_f64x2(t1, t3, 0x88);
    __m512d u2 = _mm512_shuffle_f64x2(t0, t2, 0xdd), u3 = _mm512_shuffle_f64x2(t1, t3, 0xdd);
    __m512d u4 = _mm512_shuffle_f64x2(t4, t6, 0x88), u5 = _mm512_shuffle_f64x2(t5, t7, 0x88);
    __m512d u6 = _mm512_shuffle_f64x2(t4, t6, 0xdd), u7 = _mm512_shuffle_f64x2(t5, t7, 0xdd);
    _mm512_storeu_pd(dst, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u0, u4, 0x88)));
    _mm512_storeu_pd(dst + ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u1, u5, 0x88)));
    _mm512_storeu_pd(dst + 2 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u2, u6, 0x88)));
    _mm512_storeu_pd(dst + 3 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u3, u7, 0x88)));
    _mm512_storeu_pd(dst + 4 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u0, u4, 0xdd)));
    _mm512_storeu_pd(dst + 5 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u1, u5, 0xdd)));
    _mm512_storeu_pd(dst + 6 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u2, u6, 0xdd)));
    _mm512_storeu_pd(dst + 7 * ld, _mm512_xor_pd(sg, _mm512_shuffle_f64x2(u3, u7, 0xdd)));
}
#endif

/* B (m x m, ld): diagonal = 0, lower triangle = -(upper)^T, by tiles */
static void mirror(double *B, i64 m, i64 ld)
{
    PT0;
#ifdef OPT_MIRROR8
    i64 m8 = m & ~(i64)7;
    for (i64 i0 = 8; i0 < m8; i0 += 8)                  /* full 8 x 8 tiles strictly below the diagonal */
        for (i64 j0 = 0; j0 < i0; j0 += 8)
            neg_tr8(B + j0 * ld + i0, ld, B + i0 * ld + j0, ld);
    for (i64 i0 = 0; i0 < m8; i0 += 8)                  /* diagonal 8 x 8 tiles */
        for (i64 i = i0; i < i0 + 8; i++)
            for (i64 j = i0; j < i; j++) B[i * ld + j] = -B[j * ld + i];
    for (i64 i = m8; i < m; i++)                         /* remaining rows */
        for (i64 j = 0; j < i; j++) B[i * ld + j] = -B[j * ld + i];
#else
    for (i64 i0 = 0; i0 < m; i0 += TILE) {
        i64 i1 = i0 + TILE < m ? i0 + TILE : m;
        for (i64 j0 = 0; j0 <= i0; j0 += TILE) {
            i64 j1 = j0 + TILE < m ? j0 + TILE : m;
            for (i64 i = i0; i < i1; i++) {
                i64 je = (j0 == i0) ? i : j1;
                for (i64 j = j0; j < je; j++) B[i * ld + j] = -B[j * ld + i];
            }
        }
    }
#endif
    for (i64 i = 0; i < m; i++) B[i * ld + i] = 0.0;
    PADD(3);
}

static void antisym(double *B, i64 m, i64 ld)
{
    for (i64 i = 0; i < m; i++) {
        B[i * ld + i] = 0.0;
        for (i64 j = i + 1; j < m; j++) {
            double a = B[i * ld + j], b = B[j * ld + i];
            B[i * ld + j] = (a - b) * 0.5;
            B[j * ld + i] = (b - a) * 0.5;
        }
    }
}

static i64 inv_gj(i64 f, const double *A, i64 lda, double *restrict out, i64 *perm)
{
    for (i64 r = 0; r < f; r++) memcpy(out + r * f, A + r * lda, (size_t)f * sizeof(double));
    for (i64 k = 0; k < f; k++) {
        i64 p = k; double best = out[k * f + k] < 0 ? -out[k * f + k] : out[k * f + k];
        for (i64 i = k + 1; i < f; i++) {
            double v = out[i * f + k]; v = v < 0 ? -v : v;
            if (v > best) { best = v; p = i; }
        }
        if (best == 0.0) return 1;
        perm[k] = p;
        if (p != k) {
            double *ra = out + k * f, *rb = out + p * f;
            for (i64 j = 0; j < f; j++) { double t = ra[j]; ra[j] = rb[j]; rb[j] = t; }
        }
        double *rk = out + k * f;
        double piv = 1.0 / rk[k];
        rk[k] = 1.0;
        for (i64 j = 0; j < f; j++) rk[j] *= piv;
        for (i64 i = 0; i < f; i++) {
            if (i == k) continue;
            double *ri = out + i * f;
            double fac = ri[k];
            if (fac == 0.0) continue;
            ri[k] = 0.0;
            for (i64 j = 0; j < f; j++) ri[j] -= fac * rk[j];
        }
    }
    for (i64 k = f - 1; k >= 0; k--) {
        i64 p = perm[k];
        if (p != k)
            for (i64 i = 0; i < f; i++) { double t = out[i * f + k]; out[i * f + k] = out[i * f + p]; out[i * f + p] = t; }
    }
    return 0;
}

static i64 inv_skew(getrf_t getrf, getri_t getri, i64 f, const double *A, i64 lda, double *out, i64 *ipiv,
                    double *work, i64 lwork)
{
    PT0;
    i64 info = 0;
    if (f <= FSMALL) {
        info = inv_gj(f, A, lda, out, ipiv);
    } else {
        for (i64 r = 0; r < f; r++) memcpy(out + r * f, A + r * lda, (size_t)f * sizeof(double));
        i64 N = f, LDA = f, LW = lwork;
        getrf(&N, &N, out, &LDA, ipiv, &info);
        if (info == 0) getri(&N, out, &LDA, ipiv, work, &LW, &info);
    }
    antisym(out, f, f);
    PADD(1);
    return info;
}

#ifdef OPT_DE
/* upper_prod with C packed: row i of C holds columns i .. m-1 at C[i m - i (i - 1) / 2 + (j - i)] */
static void upper_prod_packed(dgemm_t g, int ta, const double *A, i64 lda, int tb, const double *B, i64 ldb, i64 m,
                              i64 k, const double *C, double *out, i64 lo)
{
    if (m == 0) return;
    i64 nb = (m < BLOCK_MIN || NBLK <= 1) ? 1 : NBLK;
    for (i64 jb = 0; jb < nb; jb++) {
        i64 c0 = m * jb / nb, c1 = m * (jb + 1) / nb;
        if (c1 == c0) continue;
        const double *Bp = (tb == NoTrans) ? B + c0 : B + c0 * ldb;
        mm(g, ta, tb, c1, c1 - c0, k, 1.0, A, lda, Bp, ldb, out + c0, lo);
        for (i64 i = 0; i < c1; i++) {
            const double *Ci = C + i * m - i * (i - 1) / 2 - i;          /* Ci[j] = C[i][j] for j >= i */
            for (i64 j = (i > c0 ? i : c0); j < c1; j++) out[i * lo + j] += Ci[j];
        }
    }
}

/* the packed upper triangle (row r: columns r .. f-1) of a full f x f matrix */
static double *pack_upper(const double *A, i64 f)
{
    double *P = malloc((size_t)(f * (f + 1) / 2 + 1) * sizeof(double));
    if (!P) return NULL;
    for (i64 r = 0, o = 0; r < f; o += f - r, r++) memcpy(P + o, A + r * f + r, (size_t)(f - r) * sizeof(double));
    return P;
}
#endif

/* zero the upper triangle of front i and add its vI / vS entries (the forward pass; E repeats it for a leaf) */
static void assemble_front(double *M, i64 ni, i64 i, const i64 *kI_off, const int32_t *flI, const int32_t *aI,
                           const i64 *kS_off, const int32_t *flS, const int32_t *kS, const double *vI, const double *vS)
{
#ifdef OPT_MEMSET
    for (i64 r = 0; r < ni; r++) memset(M + r * ni + r, 0, (size_t)(ni - r) * sizeof(double));
#else
    memset(M, 0, (size_t)(ni * ni) * sizeof(double));
#endif
    for (i64 k = kI_off[i]; k < kI_off[i + 1]; k++) M[flI[k]] += vI[aI[k]];      /* upper entries only */
    for (i64 k = kS_off[i]; k < kS_off[i + 1]; k++) M[flS[k]] += vS[kS[k]];
}

#ifdef OPT_RUNS
/* rb[r] .. rb[r + 1]: the runs of p (p[b + 1] == p[b] + 1 inside a run); returns the number of runs */
static i64 runs_of(const int32_t *p, i64 u, i64 *rb)
{
    i64 nr = 0;
    for (i64 b = 0; b < u; b++) if (b == 0 || p[b] != p[b - 1] + 1) rb[nr++] = b;
    rb[nr] = u;
    return nr;
}
#endif

i64 nd_skew3r(i64 Nn, const i64 *n, const i64 *f, const i64 *ch, const i64 *par,
             const i64 *kI_off, const int32_t *flI, const int32_t *aI, const i64 *kS_off, const int32_t *flS,
             const int32_t *kS, const double *vI, const double *vS, const i64 *up_off, const int32_t *upos,
             const i64 *lf_off, const int32_t *pair_id, const int32_t *pair_pos, double *vals, double *rvals,
             void *dgemm_p, void *getrf_p, void *getri_p)
{
    dgemm_t g = (dgemm_t)dgemm_p; getrf_t getrf = (getrf_t)getrf_p; getri_t getri = (getri_t)getri_p;
    i64 maxn = 1, maxf = 1, maxu = 1;
    for (i64 i = 0; i < Nn; i++) {
        if (n[i] > maxn) maxn = n[i];
        if (f[i] > maxf) maxf = f[i];
        if (n[i] - f[i] > maxu) maxu = n[i] - f[i];
    }
    i64 lwork = 64 * maxf;
    double **INV = calloc((size_t)Nn, sizeof(double *)), **X = calloc((size_t)Nn, sizeof(double *));
    double **S = calloc((size_t)Nn, sizeof(double *)), **Z = calloc((size_t)Nn, sizeof(double *));
    i64 *pend = calloc((size_t)Nn, sizeof(i64));
    double *M = malloc((size_t)(maxn * maxn) * sizeof(double));
    double *work = malloc((size_t)lwork * sizeof(double));
    i64 *ipiv = malloc((size_t)maxf * sizeof(i64));
    double *ZL = malloc((size_t)(maxn * maxn) * sizeof(double));
    i64 *rb = malloc((size_t)(maxn + 2) * sizeof(i64));
#ifdef OPT_DE
    double *INVs = malloc((size_t)(maxf * maxf) * sizeof(double));      /* a front's full inverse (D, E) */
    double *Xs = malloc((size_t)(maxf * maxu + 1) * sizeof(double));    /* a leaf's X (E) */
#else
    double *INVs = NULL, *Xs = NULL;
#endif
    i64 rc = 0;
    if (!INV || !X || !S || !Z || !pend || !M || !work || !ipiv || !ZL || !rb) { rc = -1; goto out; }
#ifdef OPT_DE
    if (!INVs || !Xs) { rc = -1; goto out; }
#endif
    (void)rb;
    for (i64 i = 0; i < Nn; i++) {
        i64 ni = n[i], fi = f[i], ui = ni - fi;
        PSET(0, ni); PNODE0;
        {
            PT0;
            assemble_front(M, ni, i, kI_off, flI, aI, kS_off, flS, kS, vI, vS);
            PADD(4);
        }
        {
            PT0;
            for (int s = 0; s < 2; s++) {                  /* extend-add of the children's upper triangles */
                i64 c = ch[2 * i + s];
                if (c < 0) continue;
                const int32_t *p = upos + up_off[c]; i64 uc = up_off[c + 1] - up_off[c];
                const double *Sc = S[c];
#ifdef OPT_RUNS
                i64 nr = runs_of(p, uc, rb), r0 = 0;
                for (i64 a = 0; a < uc; a++) {
                    double *restrict row = M + p[a] * ni; const double *restrict srow = Sc + a * uc;
                    while (r0 < nr && rb[r0 + 1] <= a + 1) r0++;          /* first run that reaches past a */
                    for (i64 r = r0; r < nr; r++) {
                        i64 b0 = rb[r] > a + 1 ? rb[r] : a + 1, b1 = rb[r + 1];
                        double *restrict dst = row + p[b0]; const double *restrict src = srow + b0;
                        for (i64 j = 0; j < b1 - b0; j++) dst[j] += src[j];
                    }
                }
#else
                for (i64 a = 0; a < uc; a++) {
                    double *row = M + p[a] * ni; const double *srow = Sc + a * uc;
                    for (i64 b = a + 1; b < uc; b++) row[p[b]] += srow[b];
                }
#endif
                free(S[c]); S[c] = NULL;
            }
            PADD(2);
        }
        S[i] = malloc((size_t)(ui * ui + 1) * sizeof(double));
        if (!S[i]) { rc = -1; goto out; }
        if (fi) {
            mirror(M, fi, ni);                             /* full K_FF for its inverse */
#ifdef OPT_DE
            int leaf = ch[2 * i] < 0 && ch[2 * i + 1] < 0;
            double *Xi = leaf ? Xs : malloc((size_t)(fi * ui + 1) * sizeof(double));
            if (!Xi) { rc = -1; goto out; }
            if (!leaf) X[i] = Xi;
            if (inv_skew(getrf, getri, fi, M, ni, INVs, ipiv, work, lwork) != 0) { rc = -2; goto out; }
            mm(g, NoTrans, NoTrans, fi, ui, fi, 1.0, INVs, fi, M + fi, ni, Xi, ui);           /* X = inv K_FU */
            upper_prod(g, Trans, M + fi, ni, NoTrans, Xi, ui, ui, fi, M + fi * ni + fi, ni, S[i], ui);
            if (!leaf && !(INV[i] = pack_upper(INVs, fi))) { rc = -1; goto out; }    /* D; a leaf keeps none (E) */
#else
            INV[i] = malloc((size_t)(fi * fi) * sizeof(double));
            X[i] = malloc((size_t)(fi * ui + 1) * sizeof(double));
            if (!INV[i] || !X[i]) { rc = -1; goto out; }
            if (inv_skew(getrf, getri, fi, M, ni, INV[i], ipiv, work, lwork) != 0) { rc = -2; goto out; }
            mm(g, NoTrans, NoTrans, fi, ui, fi, 1.0, INV[i], fi, M + fi, ni, X[i], ui);       /* X = inv K_FU */
            upper_prod(g, Trans, M + fi, ni, NoTrans, X[i], ui, ui, fi, M + fi * ni + fi, ni, S[i], ui);
#endif
        } else {
            for (i64 a = 0; a < ni; a++) memcpy(S[i] + a * ni, M + a * ni, (size_t)ni * sizeof(double));
        }
        PNODE1;
    }
    for (i64 i = Nn - 1; i >= 0; i--) {
        i64 ni = n[i], fi = f[i], ui = ni - fi;
        int internal = ch[2 * i] >= 0 || ch[2 * i + 1] >= 0;
        PSET(32, ni); PNODE0;
        double *Zi = internal ? malloc((size_t)(ni * ni + 1) * sizeof(double)) : ZL;
        if (!Zi) { rc = -1; goto out; }
        i64 pi = par[i];
        if (pi >= 0) {                                     /* Z_UU upper from the parent's upper triangle, row-wise */
            PT0;
            const int32_t *p = upos + up_off[i]; i64 np_ = n[pi]; const double *PZ = Z[pi];
#ifdef OPT_RUNS
            i64 nr = runs_of(p, ui, rb), r0 = 0;
            for (i64 a = 0; a < ui; a++) {
                double *restrict zrow = Zi + (fi + a) * ni + fi; const double *restrict prow = PZ + (i64)p[a] * np_;
                while (r0 < nr && rb[r0 + 1] <= a + 1) r0++;
                for (i64 r = r0; r < nr; r++) {
                    i64 b0 = rb[r] > a + 1 ? rb[r] : a + 1, b1 = rb[r + 1];
                    memcpy(zrow + b0, prow + p[b0], (size_t)(b1 - b0) * sizeof(double));
                }
            }
#else
            for (i64 a = 0; a < ui; a++) {
                double *zrow = Zi + (fi + a) * ni + fi; const double *prow = PZ + (i64)p[a] * np_;
                for (i64 b = a + 1; b < ui; b++) zrow[b] = prow[p[b]];
            }
#endif
            if (--pend[pi] == 0) { free(Z[pi]); Z[pi] = NULL; }
            PADD(2);
            mirror(Zi + fi * ni + fi, ui, ni);
        }
        if (fi) {
#ifdef OPT_DE
            const double *Xi = X[i];
            if (!internal) {                              /* E: rebuild the leaf's INV and X as the forward pass did */
                assemble_front(M, ni, i, kI_off, flI, aI, kS_off, flS, kS, vI, vS);
                mirror(M, fi, ni);
                if (inv_skew(getrf, getri, fi, M, ni, INVs, ipiv, work, lwork) != 0) { rc = -2; goto out; }
                mm(g, NoTrans, NoTrans, fi, ui, fi, 1.0, INVs, fi, M + fi, ni, Xs, ui);
                Xi = Xs;
            }
            mm(g, NoTrans, NoTrans, fi, ui, ui, -1.0, Xi, ui, Zi + fi * ni + fi, ni, Zi + fi, ni);   /* Z_FU */
            if (!internal)
                upper_prod(g, NoTrans, Xi, ui, Trans, Zi + fi, ni, fi, ui, INVs, fi, Zi, ni);         /* Z_FF upper */
            else
                upper_prod_packed(g, NoTrans, Xi, ui, Trans, Zi + fi, ni, fi, ui, INV[i], Zi, ni);  /* D */
#else
            const double *Xi = X[i];
            mm(g, NoTrans, NoTrans, fi, ui, ui, -1.0, Xi, ui, Zi + fi * ni + fi, ni, Zi + fi, ni);   /* Z_FU */
            upper_prod(g, NoTrans, Xi, ui, Trans, Zi + fi, ni, fi, ui, INV[i], fi, Zi, ni);           /* Z_FF upper */
#endif
            for (i64 a = 0; a < fi; a++) Zi[a * ni + a] = 0.0;
        }
        if (rvals) for (i64 k = kI_off[i]; k < kI_off[i + 1]; k++) rvals[aI[k]] = Zi[flI[k]];   /* K^{-1}[a, a^1] */
        free(INV[i]); INV[i] = NULL; free(X[i]); X[i] = NULL;
        if (internal) {
            Z[i] = Zi;
            pend[i] = (ch[2 * i] >= 0) + (ch[2 * i + 1] >= 0);
        } else {
            for (i64 k = lf_off[i]; k < lf_off[i + 1]; k++) vals[pair_id[k]] = Zi[pair_pos[k]];
        }
        PNODE1;
    }
out:
    for (i64 i = 0; i < Nn; i++) {
        if (INV) free(INV[i]);
        if (X) free(X[i]);
        if (S) free(S[i]);
        if (Z) free(Z[i]);
    }
    free(INV); free(X); free(S); free(Z); free(pend);
    free(M); free(work); free(ipiv); free(ZL); free(rb); free(INVs); free(Xs);
    return rc;
}
