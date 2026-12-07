// test_excl.cpp: print the decisions of tm2d_aug.cpp's region-aware predicate excluded_c for every labelled
// self-avoiding window of 2..MMAX edges and every ceiling c in [cmin(window), cmin(window)+10], where cmin is the
// largest x - y over the window's vertices (relative to its start).
#define main aug_main
#include "tm2d_aug.cpp"
#undef main
int main(int argc, char **argv) {
    int MMAX = argc > 1 ? atoi(argv[1]) : 6;
    std::vector<int> s(MMAX), c(MMAX);
    std::vector<P2> pts(MMAX + 1);
    long cnt = 0;
    std::function<void(int)> rec = [&](int d) {
        if (d >= 2) {
            int cmin = -1000;
            for (int i = 0; i <= d; i++) cmin = std::max(cmin, pts[i].x - pts[i].y);
            for (int lab = 0; lab < (1 << d); lab++) {
                for (int i = 0; i < d; i++) c[i] = (lab >> i) & 1;
                for (int ce = cmin; ce <= cmin + 10; ce++) {
                    bool e = excluded_c(s.data(), c.data(), d, ce);
                    for (int i = 0; i < d; i++) putchar('0' + s[i]);
                    putchar(' ');
                    for (int i = 0; i < d; i++) putchar('0' + c[i]);
                    printf(" %d %d\n", ce, e ? 1 : 0);
                    cnt++;
                }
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
