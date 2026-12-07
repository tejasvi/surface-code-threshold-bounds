// test_seam.cpp: print tm2d_seam.cpp's excluded_t decisions for every labelled self-avoiding window of 2..MMAX edges
// and every start offset o0 in [OLO, OHI] (seam offset of the window's first vertex).
#define main seam_main
#include "tm2d_seam.cpp"
#undef main
int main(int argc, char **argv) {
    int MMAX = argc > 1 ? atoi(argv[1]) : 6, OLO = argc > 2 ? atoi(argv[2]) : -8, OHI = argc > 3 ? atoi(argv[3]) : 7;
    std::vector<int> s(MMAX), c(MMAX); std::vector<P2> pts(MMAX + 1);
    long cnt = 0;
    std::function<void(int)> rec = [&](int d) {
        if (d >= 2) for (int lab = 0; lab < (1 << d); lab++) {
            for (int i = 0; i < d; i++) c[i] = (lab >> i) & 1;
            for (int o0 = OLO; o0 <= OHI; o0++) {
                bool e = excluded_t(s.data(), c.data(), d, o0);
                for (int i = 0; i < d; i++) putchar('0' + s[i]);
                putchar(' '); for (int i = 0; i < d; i++) putchar('0' + c[i]);
                printf(" %d %d\n", o0, e ? 1 : 0); cnt++;
            }
        }
        if (d == MMAX) return;
        for (int st = 0; st < 4; st++) {
            if (d > 0 && st == NEG[s[d - 1]]) continue;
            P2 v = {pts[d].x + D[st][0], pts[d].y + D[st][1]};
            bool rep = false; for (int i = 0; i <= d; i++) if (l1(v, pts[i]) == 0) { rep = true; break; }
            if (rep) continue;
            pts[d + 1] = v; s[d] = st; rec(d + 1);
        }
    };
    pts[0] = {0, 0}; rec(0);
    fprintf(stderr, "decisions %ld\n", cnt);
    return 0;
}
