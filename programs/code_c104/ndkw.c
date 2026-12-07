/* REDACTED_NAME ndkw.c: the numeric phase of nd_kw_fast (real gauge) in C, with the SAME floating-point operations:
 * every matrix product is the scipy_cblas_dgemm64_ call numpy's matmul makes (row-major, no transposes, alpha 1,
 * beta 0, same leading dimensions), every inverse is numpy's np.linalg.inv procedure (column-major copy of the
 * block, identity right-hand side, scipy_dgesv_64_, copy back), and every other step is the same elementwise
 * addition / subtraction / negation / copy.  Only the per-node Python and numpy call overhead is gone.
 * Build: gcc -O2 -shared -fPIC -o libndkw.so ndkw.c   (no BLAS link: the function pointers come from numpy's
 * already-loaded OpenBLAS, passed in by nd_kw_c.py). */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
typedef void (*dgemm_t)(int order, int ta, int tb, i64 M, i64 N, i64 K, double alpha, const double *A, i64 lda,
                        const double *B, i64 ldb, double beta, double *C, i64 ldc);
typedef void (*dgesv_t)(i64 *N, i64 *NRHS, double *A, i64 *LDA, i64 *IPIV, double *B, i64 *LDB, i64 *INFO);
enum { RowMajor = 101, NoTrans = 111 };

/* C (MxN, ldc) = A (MxK, lda) @ B (KxN, ldb), as numpy matmul: zero output when K == 0 (numpy's no-BLAS branch) */
static void mm(dgemm_t g, i64 M, i64 N, i64 K, const double *A, i64 lda, const double *B, i64 ldb, double *C, i64 ldc)
{
    if (M == 0 || N == 0) return;
    if (K == 0) {
        for (i64 i = 0; i < M; i++) memset(C + i * ldc, 0, (size_t)N * sizeof(double));
        return;
    }
    g(RowMajor, NoTrans, NoTrans, M, N, K, 1.0, A, lda, B, ldb, 0.0, C, ldc);
}

/* out (f x f, contiguous) = inverse of A (f x f, row stride lda), as np.linalg.inv; returns LAPACK info */
static i64 inv(dgesv_t gesv, i64 f, const double *A, i64 lda, double *out, double *wa, double *wb, i64 *ipiv)
{
    for (i64 c = 0; c < f; c++)                    /* column-major copy: wa[c*f + r] = A[r][c] */
        for (i64 r = 0; r < f; r++) wa[c * f + r] = A[r * lda + c];
    memset(wb, 0, (size_t)(f * f) * sizeof(double));
    for (i64 i = 0; i < f; i++) wb[i * f + i] = 1.0;
    i64 N = f, NRHS = f, LDA = f, LDB = f, info = 0;
    gesv(&N, &NRHS, wa, &LDA, ipiv, wb, &LDB, &info);
    for (i64 r = 0; r < f; r++)                    /* out[r][c] = wb[c*f + r] */
        for (i64 c = 0; c < f; c++) out[r * f + c] = wb[c * f + r];
    return info;
}

/* Index arrays fl_diag, fl_od, e_od, upos, pair_id, pair_pos are int32 (all values < 2^31); offsets are int64.
 * Per node i (post-order): n[i] front size, f[i] separator size, ch[2i], ch[2i+1] children (-1: none), par[i].
 * Original entries: fl_diag[dg_off[i] .. dg_off[i+1]) flat positions (+= 1.0), fl_od / e_od[od_off[i] ..) flat
 * positions and coupling indices (+= offv[e_od]).  upos[up_off[i] .. up_off[i+1]): positions of node i's U in its
 * parent's front.  Leaves: lf_off[i] .. lf_off[i+1] into pair_id / pair_pos (flat position in the leaf's Z).
 * vals: output entries.  Returns 0, or a negative code on failure (allocation, singular block). */
i64 nd_numeric(i64 Nn, const i64 *n, const i64 *f, const i64 *ch, const i64 *par,
               const i64 *dg_off, const int32_t *fl_diag, const i64 *od_off, const int32_t *fl_od, const int32_t *e_od,
               const double *offv, const i64 *up_off, const int32_t *upos, const i64 *lf_off, const int32_t *pair_id,
               const int32_t *pair_pos, double *vals, void *dgemm_p, void *dgesv_p)
{
    dgemm_t g = (dgemm_t)dgemm_p; dgesv_t gesv = (dgesv_t)dgesv_p;
    i64 maxn = 1, maxf = 1, maxu = 1;
    for (i64 i = 0; i < Nn; i++) {
        if (n[i] > maxn) maxn = n[i];
        if (f[i] > maxf) maxf = f[i];
        if (n[i] - f[i] > maxu) maxu = n[i] - f[i];
    }
    double **INV = calloc((size_t)Nn, sizeof(double *)), **X = calloc((size_t)Nn, sizeof(double *));
    double **MUF = calloc((size_t)Nn, sizeof(double *)), **S = calloc((size_t)Nn, sizeof(double *));
    double **Z = calloc((size_t)Nn, sizeof(double *));
    i64 *pend = calloc((size_t)Nn, sizeof(i64));
    double *M = malloc((size_t)(maxn * maxn) * sizeof(double));
    double *wa = malloc((size_t)(maxf * maxf) * sizeof(double)), *wb = malloc((size_t)(maxf * maxf) * sizeof(double));
    i64 *ipiv = malloc((size_t)maxf * sizeof(i64));
    double *T = malloc((size_t)(maxu * maxu > maxu * maxf ? maxu * maxu : maxu * maxf) * sizeof(double));
    double *T2 = malloc((size_t)(maxf * maxf) * sizeof(double));
    double *NX = malloc((size_t)(maxf * maxu) * sizeof(double));
    double *ZL = malloc((size_t)(maxn * maxn) * sizeof(double));
    i64 rc = 0;
    if (!INV || !X || !MUF || !S || !Z || !pend || !M || !wa || !wb || !ipiv || !T || !T2 || !NX || !ZL) { rc = -1; goto out; }
    /* ---- forward: multifrontal LU with dense fronts ---- */
    for (i64 i = 0; i < Nn; i++) {
        i64 ni = n[i], fi = f[i], ui = ni - fi;
        memset(M, 0, (size_t)(ni * ni) * sizeof(double));
        for (i64 k = dg_off[i]; k < dg_off[i + 1]; k++) M[fl_diag[k]] += 1.0;
        for (i64 k = od_off[i]; k < od_off[i + 1]; k++) M[fl_od[k]] += offv[e_od[k]];
        for (int s = 0; s < 2; s++) {
            i64 c = ch[2 * i + s];
            if (c < 0) continue;
            const int32_t *p = upos + up_off[c]; i64 uc = up_off[c + 1] - up_off[c];
            const double *Sc = S[c];
            for (i64 a = 0; a < uc; a++) {
                double *row = M + p[a] * ni; const double *srow = Sc + a * uc;
                for (i64 b = 0; b < uc; b++) row[p[b]] += srow[b];
            }
            free(S[c]); S[c] = NULL;
        }
        if (fi) {
            INV[i] = malloc((size_t)(fi * fi) * sizeof(double));
            MUF[i] = malloc((size_t)(ui * fi + 1) * sizeof(double));
            X[i] = malloc((size_t)(fi * ui + 1) * sizeof(double));
            S[i] = malloc((size_t)(ui * ui + 1) * sizeof(double));
            if (!INV[i] || !MUF[i] || !X[i] || !S[i]) { rc = -1; goto out; }
            if (inv(gesv, fi, M, ni, INV[i], wa, wb, ipiv) != 0) { rc = -2; goto out; }
            for (i64 a = 0; a < ui; a++) memcpy(MUF[i] + a * fi, M + (fi + a) * ni, (size_t)fi * sizeof(double));
            mm(g, fi, ui, fi, INV[i], fi, M + fi, ni, X[i], ui);                 /* X = inv @ M[:f, f:] */
            mm(g, ui, ui, fi, MUF[i], fi, X[i], ui, T, ui);                      /* T = MUF @ X */
            for (i64 a = 0; a < ui; a++) {                                       /* S = M[f:, f:] - T */
                const double *mrow = M + (fi + a) * ni + fi; const double *trow = T + a * ui; double *srow = S[i] + a * ui;
                for (i64 b = 0; b < ui; b++) srow[b] = mrow[b] - trow[b];
            }
        } else {
            S[i] = malloc((size_t)(ni * ni + 1) * sizeof(double));
            if (!S[i]) { rc = -1; goto out; }
            memcpy(S[i], M, (size_t)(ni * ni) * sizeof(double));
        }
    }
    /* ---- backward: selected inversion, root first ---- */
    for (i64 i = Nn - 1; i >= 0; i--) {
        i64 ni = n[i], fi = f[i], ui = ni - fi;
        int internal = ch[2 * i] >= 0 || ch[2 * i + 1] >= 0;
        double *Zi;
        if (internal) {
            Zi = malloc((size_t)(ni * ni + 1) * sizeof(double));
            if (!Zi) { rc = -1; goto out; }
        } else {
            Zi = ZL;
        }
        i64 pi = par[i];
        if (pi >= 0) {                                                           /* ZUU = parent's Z[p, p] */
            const int32_t *p = upos + up_off[i]; i64 np_ = n[pi]; const double *PZ = Z[pi];
            for (i64 a = 0; a < ui; a++) {
                double *zrow = Zi + (fi + a) * ni + fi; const double *prow = PZ + p[a] * np_;
                for (i64 b = 0; b < ui; b++) zrow[b] = prow[p[b]];
            }
            if (--pend[pi] == 0) { free(Z[pi]); Z[pi] = NULL; }
        }
        if (fi) {
            const double *Xi = X[i];
            for (i64 k = 0; k < fi * ui; k++) NX[k] = -Xi[k];                   /* -X */
            mm(g, fi, ui, ui, NX, ui, Zi + fi * ni + fi, ni, Zi + fi, ni);      /* ZFU = -X @ ZUU */
            mm(g, ui, fi, ui, Zi + fi * ni + fi, ni, MUF[i], fi, T, fi);        /* T = ZUU @ MUF */
            for (i64 k = 0; k < ui * fi; k++) T[k] = -T[k];
            mm(g, ui, fi, fi, T, fi, INV[i], fi, Zi + fi * ni, ni);             /* ZUF = T @ inv */
            mm(g, fi, fi, ui, Xi, ui, Zi + fi * ni, ni, T2, fi);                 /* T2 = X @ ZUF */
            for (i64 a = 0; a < fi; a++) {                                       /* ZFF = inv - T2 */
                double *zrow = Zi + a * ni; const double *irow = INV[i] + a * fi, *trow = T2 + a * fi;
                for (i64 b = 0; b < fi; b++) zrow[b] = irow[b] - trow[b];
            }
        }
        free(INV[i]); INV[i] = NULL; free(X[i]); X[i] = NULL; free(MUF[i]); MUF[i] = NULL;
        if (internal) {
            Z[i] = Zi;
            pend[i] = (ch[2 * i] >= 0) + (ch[2 * i + 1] >= 0);
        } else {
            for (i64 k = lf_off[i]; k < lf_off[i + 1]; k++) vals[pair_id[k]] = Zi[pair_pos[k]];
        }
    }
out:
    for (i64 i = 0; i < Nn; i++) {
        if (INV) free(INV[i]);
        if (X) free(X[i]);
        if (MUF) free(MUF[i]);
        if (S) free(S[i]);
        if (Z) free(Z[i]);
    }
    free(INV); free(X); free(MUF); free(S); free(Z); free(pend);
    free(M); free(wa); free(wb); free(ipiv); free(T); free(T2); free(NX); free(ZL);
    return rc;
}
