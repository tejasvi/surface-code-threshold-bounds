// D2: exact check of the potential rows.
// usage: verify_rows PREFIX HFILE P_NUM P_DEN X_NUM X_DEN LAM_NUM LAM_DEN
// Row i:  sum_{(i -> j, l)} w_l H_j <= lam H_i  with w_E = p X, w_C = (1-p)/X, p = Pn/Pd, X = Xn/Xd, lam = Ln/Ld.
// Multiply by Pd * Xn * Xd * Ld (all positive):
//   w_E -> Pn * Xn * Xn * Ld,   w_C -> (Pd - Pn) * Xd * Xd * Ld,   RHS -> Ln * Pd * Xn * Xd * H_i.
// Integer arithmetic in unsigned __int128 (every H_i >= 1 is checked; overflow is impossible for H < 2^40 and the
// small numerators used, and is guarded by an explicit bound check).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>

typedef unsigned __int128 u128;

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: verify_rows PREFIX HFILE Pn Pd Xn Xd Ln Ld\n"); return 2; }
    char fn[4096];
    unsigned long long Pn = strtoull(argv[3], 0, 10), Pd = strtoull(argv[4], 0, 10);
    unsigned long long Xn = strtoull(argv[5], 0, 10), Xd = strtoull(argv[6], 0, 10);
    unsigned long long Ln = strtoull(argv[7], 0, 10), Ld = strtoull(argv[8], 0, 10);
    if (!(Pn > 0 && Pn < Pd && Xn > 0 && Xd > 0 && Ln > 0 && Ln < Ld)) { fprintf(stderr, "bad parameters\n"); return 2; }
    FILE *fh = fopen(argv[2], "rb");
    if (!fh) { perror("H"); return 2; }
    std::vector<int64_t> H;
    {
        int64_t x;
        while (fread(&x, 8, 1, fh) == 1) H.push_back(x);
        fclose(fh);
    }
    size_t n = H.size();
    for (size_t i = 0; i < n; i++) if (H[i] < 1 || H[i] > ((int64_t)1 << 40)) { fprintf(stderr, "H out of range at %zu\n", i); return 3; }
    u128 wE = (u128)Pn * Xn * Xn * Ld;
    u128 wC = (u128)(Pd - Pn) * Xd * Xd * Ld;
    u128 rc = (u128)Ln * Pd * Xn * Xd;
    if (wE > ((u128)1 << 70) || wC > ((u128)1 << 70) || rc > ((u128)1 << 70)) { fprintf(stderr, "numerators too large\n"); return 3; }
    std::vector<u128> lhs(n, 0);
    snprintf(fn, sizeof fn, "%s.trans", argv[1]);
    FILE *ft = fopen(fn, "rb");
    if (!ft) { perror("trans"); return 2; }
    long nt = 0;
    unsigned char rec[9];
    while (fread(rec, 9, 1, ft) == 1) {
        int32_t a, b; uint8_t e;
        a = (int32_t)((uint32_t)rec[0] | ((uint32_t)rec[1] << 8) | ((uint32_t)rec[2] << 16) | ((uint32_t)rec[3] << 24));
        b = (int32_t)((uint32_t)rec[4] | ((uint32_t)rec[5] << 8) | ((uint32_t)rec[6] << 16) | ((uint32_t)rec[7] << 24));
        e = rec[8];
        if (a < 0 || b < 0 || (size_t)a >= n || (size_t)b >= n || e > 1) { fprintf(stderr, "bad record %ld\n", nt); return 3; }
        lhs[a] += (e ? wE : wC) * (u128)H[b];
        nt++;
    }
    fclose(ft);
    long bad = 0;
    double worst = 0.0;
    for (size_t i = 0; i < n; i++) {
        u128 r = rc * (u128)H[i];
        double q = (double)lhs[i] / (double)r;
        if (q > worst) worst = q;
        if (lhs[i] > r) bad++;
    }
    printf("{\"states\": %zu, \"transitions\": %ld, \"rows_violated\": %ld, \"max_lhs_over_rhs\": %.12f, \"verdict\": \"%s\"}\n",
           n, nt, bad, worst, bad == 0 ? "ALL ROWS HOLD" : "FAIL");
    return bad == 0 ? 0 : 1;
}
