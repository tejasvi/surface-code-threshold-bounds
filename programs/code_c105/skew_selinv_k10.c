/* REDACTED_NAME skew_selinv_k10.c (REDACTED_NAME A4 part (i'), 2026-11-26): k8's skew_selinv.c (REDACTED_SHA) with one switch, TRI, for the
 * two upper-triangle products (the forward Schur complement and the backward Z_FF).  TRI 0 (the default) runs k8's
 * upper_prod / upper_prod_packed unchanged: k8's arithmetic bit for bit.  TRI 1, for every product with m >= TRI_MIN:
 * recursive halving of the triangle, the upper-right block of each half by one dgemm and the diagonal blocks of at most
 * TRI_B rows in full (k8: 8 block columns, rows 0 .. c1 per dgemm, so 9/16 of the full product's flops instead of about
 * 1/2 + TRI_B / (2m)); each dgemm has beta 0 and C is added after it, in k8's order (product, then + C).  Only the dgemm
 * call shapes change, so an entry can differ from k8's where OpenBLAS sums it in another kernel path: a new pin.
 * OpenBLAS's own cblas_dgemmt (0.3.34) was 4.5-7x slower than k8's block columns (REDACTED_NAME/A/REDACTED_NAME_runs/A4_bench_gemmt_1).
 * Exported in addition to k8's: skew_selinv_set_tri(tri, tri_min, tri_b) and skew_selinv_get_tri(out[3]).
 * Build: gcc -O3 -march=x86-64-v4 -shared -fPIC -o libskew_selinv_k10.so skew_selinv_k10.c
 * k8's header follows.
 * REDACTED_NAME skew_selinv.c (item 2 for q = .105; NOT bit-identical to mpk2 unless the legacy switch is on): the frozen q = .103
 * certificate kernel (REDACTED_NAME r2m_tree_q103/code_q103mpk2_20261106/ndkw_skew3r.c REDACTED_SHA: REDACTED_NAME's cskew3r kernel with
 * the item-5 data movement and REDACTED_NAME's D+E storage) with a skew-symmetric inverse of every front's K_FF:
 *   f <  FSW0          the mpk2 inverse inv_skew (inv_gj + antisym up to FSMALL, getrf + getri + antisym above), after
 *                      the mirror of K_FF as in mpk2; with FSW0 above every f (the legacy switch, fsw0 = 1 << 40) the
 *                      library computes exactly what mpk2 computes;
 *   FSW0 <= f <= FSW1  skew_inverse_sweep: Gauss-Jordan sweeps on 2 x 2 pivot blocks chosen by rook search on the
 *                      unswept indices (that submatrix is the current Schur complement), upper triangle only (a sweep
 *                      keeps the matrix skew): f^3 flops instead of 2 f^3;
 *   f >  FSW1          skew_inverse_ldlt: P K P^T = L D L^T with 2 x 2 rook pivots (|L| <= 1), panels of NBK columns with
 *                      lazy column updates and one dgemm update of the trailing upper triangle per panel; U = L^{-1} by
 *                      LAPACK dtrtri; the upper triangle of U^T D^{-1} U by one dgemm per block column of NBC; mirrored
 *                      by tiles and permuted by one gather: about f^3 flops.
 * The new paths read only the upper triangle of K_FF (no mirror before them) and return an exactly skew inverse.  The
 * forward pass and D+E's backward rebuild of a leaf both call kff_inverse; D packs the inverse's upper triangle as before.
 * All scratch (wsk, iwk, flg) is allocated per call in skew_selinv, so K windows may run in threads; the parameters are
 * set once by skew_selinv_params; the profile-only cur/prof_acc are as in mpk2.
 * Exported: skew_selinv (mpk2's nd_skew3r arguments plus a dtrtri pointer) and skew_selinv_params.
 * Build: gcc -O3 -march=x86-64-v4 -shared -fPIC -o libskew_selinv.so skew_selinv.c   (-DPROF: profiling build) */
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
#include <math.h>
typedef void (*trtri_t)(const char *uplo, const char *diag, i64 *n, double *a, i64 *lda, i64 *info, size_t lu, size_t ld);
static i64 BLOCK_MIN = 192, NBLK = 8, FSMALL = 96, TILE = 32;
static i64 FSW0 = 2, FSW1 = 384, NBK = 64, NBC = 64;      /* tuned on a W1118 window (REDACTED_NAME kopt/runs/tune6a-c.out) */

void skew_selinv_params(i64 block_min, i64 nblk, i64 fsmall, i64 fsw0, i64 fsw1, i64 nbk)
{
    BLOCK_MIN = block_min; NBLK = nblk; FSMALL = fsmall; FSW0 = fsw0; FSW1 = fsw1; NBK = nbk; NBC = nbk;
}

/* the parameters as the library holds them, for the engine record and the activation assert (REDACTED_NAME B4.123 d2):
 * out[7] = BLOCK_MIN, NBLK, FSMALL, FSW0, FSW1, NBK, NBC */
void skew_selinv_get_params(i64 *out)
{
    out[0] = BLOCK_MIN; out[1] = NBLK; out[2] = FSMALL; out[3] = FSW0; out[4] = FSW1; out[5] = NBK; out[6] = NBC;
}

static i64 TRI = 0, TRI_MIN = 256, TRI_B = 128;           /* TRI 0: k8's upper products */

void skew_selinv_set_tri(i64 tri, i64 tri_min, i64 tri_b)
{
    TRI = tri; TRI_MIN = tri_min; TRI_B = tri_b < 1 ? 1 : tri_b;
}

void skew_selinv_get_tri(i64 *out)
{
    out[0] = TRI; out[1] = TRI_MIN; out[2] = TRI_B;
}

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

/* TRI 1: the product as below on rows r0 .. r1 of out; C full (ld lc) or, with lc < 0, packed upper rows of an m x m
 * matrix (row i holds columns i .. m-1 at C[i m - i (i - 1) / 2 + (j - i)]) */
typedef struct { dgemm_t g; int ta, tb; const double *A, *B, *C; i64 lda, ldb, lc, m, k; double *out; i64 lo; } tri_t;

static void tri_blk(const tri_t *t, i64 r0, i64 r1, i64 c0, i64 c1)
{
    const double *Ap = (t->ta == NoTrans) ? t->A + r0 * t->lda : t->A + r0;
    const double *Bp = (t->tb == NoTrans) ? t->B + c0 : t->B + c0 * t->ldb;
    mm(t->g, t->ta, t->tb, r1 - r0, c1 - c0, t->k, 1.0, Ap, t->lda, Bp, t->ldb, t->out + r0 * t->lo + c0, t->lo);
    if (!t->C) return;
    for (i64 i = r0; i < r1; i++) {
        const double *Ci = t->lc >= 0 ? t->C + i * t->lc : t->C + i * t->m - i * (i - 1) / 2 - i;
        double *o = t->out + i * t->lo;
        for (i64 j = (i > c0 ? i : c0); j < c1; j++) o[j] += Ci[j];
    }
}

static void tri_rec(const tri_t *t, i64 r0, i64 r1)
{
    if (r1 - r0 <= TRI_B) { tri_blk(t, r0, r1, r0, r1); return; }
    i64 mid = (r0 + r1) / 2;
    tri_rec(t, r0, mid);
    tri_blk(t, r0, mid, mid, r1);
    tri_rec(t, mid, r1);
}

/* upper triangle (diagonal blocks computed in full) of out (m x m, ld lo) = C (upper, ld lc) + op(A) op(B) */
static void upper_prod(dgemm_t g, int ta, const double *A, i64 lda, int tb, const double *B, i64 ldb, i64 m, i64 k,
                       const double *C, i64 lc, double *out, i64 lo)
{
    if (m == 0) return;
    if (TRI && m >= TRI_MIN) {
        tri_t t = {g, ta, tb, A, B, C, lda, ldb, lc, m, k, out, lo};
        tri_rec(&t, 0, m);
        return;
    }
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

/* ---- skew-symmetric inverses of K_FF (tested in REDACTED_NAME kopt/skewsweep.c, kopt/skewinv2.c and kopt/k6) ---- */
/* largest |X(i, c)| over unswept i != c (first one on ties), X skew stored in its upper triangle */
static inline void unswept_column_max(const double *X, i64 f, const unsigned char *swept, i64 c, i64 *arg, double *mx)
{
    double m = 0.0; i64 r = -1;
    for (i64 i = 0; i < c; i++) if (!swept[i]) { double v = fabs(X[i * f + c]); if (v > m) { m = v; r = i; } }
    const double *xc = X + c * f;
    for (i64 i = c + 1; i < f; i++) if (!swept[i]) { double v = fabs(xc[i]); if (v > m) { m = v; r = i; } }
    *arg = r; *mx = m;
}

/* full row a of the skew X stored in its upper triangle */
static inline void skew_row(const double *X, i64 f, i64 a, double *p)
{
    for (i64 i = 0; i < a; i++) p[i] = -X[i * f + a];
    p[a] = 0.0;
    memcpy(p + a + 1, X + a * f + a + 1, (size_t)(f - a - 1) * sizeof(double));
}

/* ws: 3 f doubles; flag: f bytes */
static i64 skew_inverse_sweep(i64 f, const double *A, i64 lda, double *restrict X, double *ws, unsigned char *swept)
{
    double *pa = ws, *pb = ws + f;
    for (i64 i = 0; i < f; i++) memcpy(X + i * f, A + i * lda, (size_t)f * sizeof(double));
    memset(swept, 0, (size_t)f);
    for (i64 step = 0; 2 * step < f; step++) {
        i64 c = 0;
        while (swept[c]) c++;
        i64 r = -1; double lam = 0.0;
        unswept_column_max(X, f, swept, c, &r, &lam);
        if (lam == 0.0) return 1;
        for (;;) {
            i64 s = -1; double sig = 0.0;
            unswept_column_max(X, f, swept, r, &s, &sig);
            if (sig <= lam) break;
            c = r; r = s; lam = sig;
        }
        i64 a = c < r ? c : r, b = c < r ? r : c;
        double e = X[a * f + b], ie = 1.0 / e;
        skew_row(X, f, a, pa); skew_row(X, f, b, pb);
        pa[b] = pb[a] = 0.0;
        for (i64 i = 0; i < f; i++) {                       /* A_qq upper += (pb[i] pa[j] - pa[i] pb[j]) / e */
            if (pa[i] == 0.0 && pb[i] == 0.0) continue;     /* a zero row of the pivot block changes nothing */
            double al = pb[i] * ie, be = -pa[i] * ie;
            double *xi = X + i * f;
            for (i64 j = i + 1; j < f; j++) xi[j] += al * pa[j] + be * pb[j];
        }
        /* pivot rows: A'[a][j] = -pb[j] / e, A'[b][j] = pa[j] / e (stored where j > a, resp. j > b; else as the column) */
        for (i64 j = 0; j < f; j++) {
            if (j == a || j == b) continue;
            double va = -pb[j] * ie, vb = pa[j] * ie;
            if (j > a) X[a * f + j] = va; else X[j * f + a] = -va;
            if (j > b) X[b * f + j] = vb; else X[j * f + b] = -vb;
        }
        X[a * f + b] = -ie;
        swept[a] = swept[b] = 1;
    }
    for (i64 i = 0; i < f; i++) {                           /* mirror */
        double *xi = X + i * f;
        for (i64 j = 0; j < i; j++) xi[j] = -X[j * f + i];
        xi[i] = 0.0;
    }
    return 0;
}

/* symmetric swap of a and b (both >= k) in the storage described above */
static void skew_symmetric_swap(double *A, i64 f, i64 k, i64 a, i64 b)
{
    if (a == b) return;
    if (a > b) { i64 t = a; a = b; b = t; }
    double *ra = A + a * f, *rb = A + b * f, t;
    for (i64 j = 0; j < k; j++) { t = ra[j]; ra[j] = rb[j]; rb[j] = t; }
    for (i64 i = k; i < a; i++) { double *ri = A + i * f; t = ri[a]; ri[a] = ri[b]; ri[b] = t; }
    for (i64 i = a + 1; i < b; i++) { double x = ra[i]; ra[i] = -A[i * f + b]; A[i * f + b] = -x; }
    ra[b] = -ra[b];
    for (i64 j = b + 1; j < f; j++) { t = ra[j]; ra[j] = rb[j]; rb[j] = t; }
}

static inline void swap_entries(double *v, i64 a, i64 b) { double t = v[a]; v[a] = v[b]; v[b] = t; }

/* column c of the stored trailing matrix, rows [k, f): A[i][c] above the diagonal, -A[c][i] below, 0 on it */
static void trailing_column(const double *A, i64 f, i64 k, i64 c, double *v)
{
    for (i64 i = k; i < c; i++) v[i] = A[i * f + c];
    v[c] = 0.0;
    const double *rc = A + c * f;
    for (i64 i = c + 1; i < f; i++) v[i] = -rc[i];
}

/* lower = -upper by 32 x 32 tiles, diagonal 0 */
static void mirror_skew_tiled(double *X, i64 f)
{
    const i64 T = 32;
    for (i64 i0 = 0; i0 < f; i0 += T) {
        i64 i1 = i0 + T < f ? i0 + T : f;
        for (i64 j0 = 0; j0 <= i0; j0 += T) {
            i64 j1 = j0 + T < f ? j0 + T : f;
            for (i64 i = i0; i < i1; i++) {
                i64 je = j0 == i0 ? i : j1;
                double *ri = X + i * f;
                for (i64 j = j0; j < je; j++) ri[j] = -X[j * f + i];
            }
        }
    }
    for (i64 i = 0; i < f; i++) X[i * f + i] = 0.0;
}

/* rook pivot search on columns given by colfn, swaps, pivot columns; shared by both versions through a callback-free
 * macro-like helper: the caller supplies v0 = column k (already formed) and a function to form other columns */

/* ---- the inverse from the factors: F holds L in its strictly lower part (L[2j+1][2j] = 0), d[j], sw[]; on entry the
 * lower part of F must already hold U = L^{-1}.  out = P^T (U^T D^{-1} U) P.  W: f x f scratch. ---- */
static void skew_inverse_from_ldlt(i64 f, double *F, const double *d, const i64 *sw, double *W, double *out, i64 *perm, dgemm_t g,
                       i64 nbc)
{
    for (i64 i = 0; i < f; i++) {                           /* clean U: upper 0, diagonal 1 */
        double *r = F + i * f;
        r[i] = 1.0;
        memset(r + i + 1, 0, (size_t)(f - i - 1) * sizeof(double));
    }
    for (i64 j = 0; 2 * j < f; j++) {                       /* W = D^{-1} U, rows up to column 2j+1 */
        const double *u0 = F + (2 * j) * f, *u1 = F + (2 * j + 1) * f;
        double *w0 = W + (2 * j) * f, *w1 = W + (2 * j + 1) * f, inv = 1.0 / d[j];
        i64 ce = 2 * j + 2;
        for (i64 c = 0; c < ce; c++) { w0[c] = -u1[c] * inv; w1[c] = u0[c] * inv; }
        memset(w0 + ce, 0, (size_t)(f - ce) * sizeof(double));
        memset(w1 + ce, 0, (size_t)(f - ce) * sizeof(double));
    }
    if (g) {                                                /* out[0:J1, J0:J1] = U[J0:f, 0:J1]^T W[J0:f, J0:J1] */
        for (i64 J0 = 0; J0 < f; J0 += nbc) {
            i64 J1 = J0 + nbc < f ? J0 + nbc : f;
            g(RowMajor, Trans, NoTrans, J1, J1 - J0, f - J0, 1.0, F + J0 * f, f, W + J0 * f + J0, f, 0.0, out + J0, f);
        }
    } else {
        for (i64 i = 0; i < f; i++) memset(out + i * f, 0, (size_t)f * sizeof(double));
        for (i64 k = 0; k < f; k++) {                       /* out[i][c] += U[k][i] W[k][c], i <= k, i < c <= k + 1 */
            const double *uk = F + k * f, *wk = W + k * f;
            i64 ce = k + 2 < f ? k + 2 : f;
            for (i64 i = 0; i <= k; i++) {
                double u = uk[i];
                if (u == 0.0) continue;
                double *o = out + i * f;
                for (i64 c = i + 1; c < ce; c++) o[c] += u * wk[c];
            }
        }
    }
    mirror_skew_tiled(out, f);
    for (i64 i = 0; i < f; i++) perm[i] = i;                /* position i holds original index perm[i] */
    for (i64 k = 0; k < f; k++) { i64 t = perm[k]; perm[k] = perm[sw[k]]; perm[sw[k]] = t; }
    for (i64 i = 0; i < f; i++) {                           /* W[perm[i]][perm[j]] = out[i][j] */
        const double *src = out + i * f;
        double *dst = W + perm[i] * f;
        for (i64 j = 0; j < f; j++) dst[perm[j]] = src[j];
    }
    memcpy(out, W, (size_t)(f * f) * sizeof(double));
}

/* ---- blocked ---- */
/* lazily updated column c, rows [k, f): stored column minus sum_{m<jj} L[c][k0+m] WT[m][.] */
static void ldlt_lazy_column(const double *A, i64 f, const double *WT, i64 k0, i64 jj, i64 k, i64 c, double *v)
{
    trailing_column(A, f, k, c, v);
    const double *lc = A + c * f + k0;
    for (i64 m = 0; m < jj; m++) {
        double l = lc[m];
        if (l == 0.0) continue;
        const double *w = WT + m * f;
        for (i64 i = k; i < f; i++) v[i] -= l * w[i];
    }
    v[c] = 0.0;
}

static i64 skew_ldlt_panels(i64 f, double *A, double *d, i64 *sw, double *WT, double *v0, double *v1, i64 nb, dgemm_t g)
{
    for (i64 k0 = 0; k0 < f; k0 += nb) {
        i64 kb = f - k0 < nb ? f - k0 : nb;
        for (i64 jj = 0; jj < kb; jj += 2) {
            i64 k = k0 + jj;
            i64 c = k, r = -1; double lam = 0.0;
            ldlt_lazy_column(A, f, WT, k0, jj, k, c, v0);
            for (i64 i = k; i < f; i++) if (i != c) { double a = fabs(v0[i]); if (a > lam) { lam = a; r = i; } }
            if (lam == 0.0) return 1;
            for (;;) {
                ldlt_lazy_column(A, f, WT, k0, jj, k, r, v1);
                i64 s = -1; double sig = 0.0;
                for (i64 i = k; i < f; i++) if (i != r) { double a = fabs(v1[i]); if (a > sig) { sig = a; s = i; } }
                if (sig <= lam) break;
                c = r; r = s; lam = sig;
                double *t = v0; v0 = v1; v1 = t;
            }
            skew_symmetric_swap(A, f, k, k, c); swap_entries(v0, k, c); swap_entries(v1, k, c);
            for (i64 m = 0; m < jj; m++) swap_entries(WT + m * f, k, c);
            if (r == k) r = c;
            skew_symmetric_swap(A, f, k, k + 1, r); swap_entries(v0, k + 1, r); swap_entries(v1, k + 1, r);
            for (i64 m = 0; m < jj; m++) swap_entries(WT + m * f, k + 1, r);
            sw[k] = c; sw[k + 1] = r;
            double dk = v1[k];
            if (dk == 0.0) return 1;
            double inv = 1.0 / dk;
            d[k / 2] = dk;
            double *w0 = WT + jj * f, *w1 = WT + (jj + 1) * f;
            for (i64 i = k + 2; i < f; i++) {               /* L columns; W = L E = C */
                double *ri = A + i * f;
                ri[k] = v1[i] * inv; ri[k + 1] = -v0[i] * inv;
                w0[i] = v0[i]; w1[i] = v1[i];
            }
            A[(k + 1) * f + k] = 0.0;
        }
        i64 k1 = k0 + kb, m = f - k1;                       /* trailing upper triangle -= W L^T, by column blocks */
        if (m > 0) {
            i64 step = (m + 7) / 8;
            if (step < 64) step = 64;
            for (i64 c0 = k1; c0 < f; c0 += step) {
                i64 c1 = c0 + step < f ? c0 + step : f;
                g(RowMajor, Trans, Trans, c1 - k1, c1 - c0, kb, -1.0, WT + k1, f, A + c0 * f + k0, f, 1.0, A + k1 * f + c0, f);
            }
        }
    }
    return 0;
}

/* out = A^{-1}; A (f x f, ld lda) skew; ws: 2 f^2 + nb f + 3 f doubles; iw: 2 f */
static i64 skew_inverse_ldlt(i64 f, const double *A, i64 lda, double *out, double *ws, i64 *iw, i64 nb, i64 nbc, void *gp, void *tp)
{
    dgemm_t g = (dgemm_t)gp; trtri_t trtri = (trtri_t)tp;
    double *F = ws, *W = ws + f * f, *WT = ws + 2 * f * f, *d = WT + nb * f, *v0 = d + f, *v1 = v0 + f;
    for (i64 i = 0; i < f; i++) memcpy(F + i * f, A + i * lda, (size_t)f * sizeof(double));
    if (skew_ldlt_panels(f, F, d, iw, WT, v0, v1, nb, g)) return 1;
    i64 n = f, ld = f, info = 0;
    trtri("U", "U", &n, F, &ld, &info, 1, 1);               /* row-major strictly lower = column-major strictly upper */
    if (info != 0) return 2;
    skew_inverse_from_ldlt(f, F, d, iw, W, out, iw + f, g, nbc);
    return 0;
}

/* K_FF^{-1} into out (f x f, ld f): the mpk2 inverse below FSW0 (it needs the full K_FF: the caller mirrors it first),
 * the sweep up to FSW1, the block LDL^T above (both read only the upper triangle) */
static i64 kff_inverse(getrf_t getrf, getri_t getri, trtri_t trtri, dgemm_t g, i64 f, const double *A, i64 lda, double *out,
                       i64 *ipiv, double *work, i64 lwork, double *wsk, i64 *iwk, unsigned char *flg)
{
    if (f < FSW0) return inv_skew(getrf, getri, f, A, lda, out, ipiv, work, lwork);
    PT0;
    i64 info = f <= FSW1 ? skew_inverse_sweep(f, A, lda, out, wsk, flg)
                         : skew_inverse_ldlt(f, A, lda, out, wsk, iwk, NBK, NBC, (void *)g, (void *)trtri);
    PADD(1);
    return info;
}

#ifdef OPT_DE
/* upper_prod with C packed: row i of C holds columns i .. m-1 at C[i m - i (i - 1) / 2 + (j - i)] */
static void upper_prod_packed(dgemm_t g, int ta, const double *A, i64 lda, int tb, const double *B, i64 ldb, i64 m,
                              i64 k, const double *C, double *out, i64 lo)
{
    if (m == 0) return;
    if (TRI && m >= TRI_MIN) {
        tri_t t = {g, ta, tb, A, B, C, lda, ldb, -1, m, k, out, lo};
        tri_rec(&t, 0, m);
        return;
    }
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

i64 skew_selinv(i64 Nn, const i64 *n, const i64 *f, const i64 *ch, const i64 *par,
             const i64 *kI_off, const int32_t *flI, const int32_t *aI, const i64 *kS_off, const int32_t *flS,
             const int32_t *kS, const double *vI, const double *vS, const i64 *up_off, const int32_t *upos,
             const i64 *lf_off, const int32_t *pair_id, const int32_t *pair_pos, double *vals, double *rvals,
             void *dgemm_p, void *getrf_p, void *getri_p, void *trtri_p)
{
    dgemm_t g = (dgemm_t)dgemm_p; getrf_t getrf = (getrf_t)getrf_p; getri_t getri = (getri_t)getri_p; trtri_t trtri = (trtri_t)trtri_p;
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
    i64 nwk = maxf > FSW1 ? 2 * maxf * maxf + NBK * maxf + 3 * maxf : 3 * maxf + 8;      /* kff_inverse scratch, per call */
    double *wsk = malloc((size_t)nwk * sizeof(double));
    i64 *iwk = malloc((size_t)(2 * maxf) * sizeof(i64));
    unsigned char *flg = malloc((size_t)maxf);
#ifdef OPT_DE
    double *INVs = malloc((size_t)(maxf * maxf) * sizeof(double));      /* a front's full inverse (D, E) */
    double *Xs = malloc((size_t)(maxf * maxu + 1) * sizeof(double));    /* a leaf's X (E) */
#else
    double *INVs = NULL, *Xs = NULL;
#endif
    i64 rc = 0;
    if (!INV || !X || !S || !Z || !pend || !M || !work || !ipiv || !ZL || !rb || !wsk || !iwk || !flg) { rc = -1; goto out; }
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
            if (fi < FSW0) mirror(M, fi, ni);              /* full K_FF for the legacy inverse only */
#ifdef OPT_DE
            int leaf = ch[2 * i] < 0 && ch[2 * i + 1] < 0;
            double *Xi = leaf ? Xs : malloc((size_t)(fi * ui + 1) * sizeof(double));
            if (!Xi) { rc = -1; goto out; }
            if (!leaf) X[i] = Xi;
            if (kff_inverse(getrf, getri, trtri, g, fi, M, ni, INVs, ipiv, work, lwork, wsk, iwk, flg) != 0) { rc = -2; goto out; }
            mm(g, NoTrans, NoTrans, fi, ui, fi, 1.0, INVs, fi, M + fi, ni, Xi, ui);           /* X = inv K_FU */
            upper_prod(g, Trans, M + fi, ni, NoTrans, Xi, ui, ui, fi, M + fi * ni + fi, ni, S[i], ui);
            if (!leaf && !(INV[i] = pack_upper(INVs, fi))) { rc = -1; goto out; }    /* D; a leaf keeps none (E) */
#else
            INV[i] = malloc((size_t)(fi * fi) * sizeof(double));
            X[i] = malloc((size_t)(fi * ui + 1) * sizeof(double));
            if (!INV[i] || !X[i]) { rc = -1; goto out; }
            if (kff_inverse(getrf, getri, trtri, g, fi, M, ni, INV[i], ipiv, work, lwork, wsk, iwk, flg) != 0) { rc = -2; goto out; }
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
                if (fi < FSW0) mirror(M, fi, ni);
                if (kff_inverse(getrf, getri, trtri, g, fi, M, ni, INVs, ipiv, work, lwork, wsk, iwk, flg) != 0) { rc = -2; goto out; }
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
    free(M); free(work); free(ipiv); free(ZL); free(rb); free(INVs); free(Xs); free(wsk); free(iwk); free(flg);
    return rc;
}
