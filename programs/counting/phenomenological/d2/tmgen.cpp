// D2: labelled-path state graph on the bulk cubic lattice, windows of 2..M edges, rules M, J, S, P
// (same rules as d2/tm_bulk2.py; independent C++ implementation for speed).
// usage: tmgen M OUTPREFIX      writes OUTPREFIX.states (K steps + K labels per state, as text "s..s l..l")
//                               and OUTPREFIX.trans (binary records: int32 from, int32 to, uint8 isE)
// Directions (t,X,Y): 0 +t, 1 -t, 2 +X, 3 -X, 4 +Y, 5 -Y.  phi(t,X,Y) = 81 t + X + 9 Y.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <climits>
#include <functional>

static const int D[6][3] = {{1, 0, 0}, {-1, 0, 0}, {0, 1, 0}, {0, -1, 0}, {0, 0, 1}, {0, 0, -1}};
static const int NEG[6] = {1, 0, 3, 2, 5, 4};
static inline long phi(const int *v) { return 81L * v[0] + v[1] + 9L * v[2]; }
static inline long phis(int s) { return phi(D[s]); }

struct P3 { int x[3]; };
static inline int l1(const P3 &a, const P3 &b) {
    return std::abs(a.x[0] - b.x[0]) + std::abs(a.x[1] - b.x[1]) + std::abs(a.x[2] - b.x[2]);
}
static inline long edgephi(const P3 &a, const P3 &b) { return phi(a.x) + phi(b.x); }

// minimum Phi over l1 geodesics from a to b: unit steps sorted by phi increment ascending
static long canon_phi(const P3 &a, const P3 &b) {
    int st[64]; int n = 0;
    for (int ax = 0; ax < 3; ax++) {
        int d = b.x[ax] - a.x[ax];
        int s = (d > 0) ? 2 * ax : 2 * ax + 1;
        for (int k = 0; k < std::abs(d); k++) st[n++] = s;
    }
    std::sort(st, st + n, [](int u, int v) { return phis(u) < phis(v); });
    long tot = 0; P3 x = a;
    for (int i = 0; i < n; i++) {
        P3 y = x; for (int c = 0; c < 3; c++) y.x[c] += D[st[i]][c];
        tot += edgephi(x, y); x = y;
    }
    return tot;
}

// (min cost, min Phi among min-cost pairings), canonical geodesic per pair
static void min_pairing(std::vector<P3> &T, long &cost, long &ph) {
    if (T.empty()) { cost = 0; ph = 0; return; }
    long bc = LONG_MAX, bp = LONG_MAX;
    P3 a = T[0];
    for (size_t i = 1; i < T.size(); i++) {
        std::vector<P3> rest;
        for (size_t j = 1; j < T.size(); j++) if (j != i) rest.push_back(T[j]);
        long c, f; min_pairing(rest, c, f);
        long cc = l1(a, T[i]) + c, ff = canon_phi(a, T[i]) + f;
        if (cc < bc || (cc == bc && ff < bp)) { bc = cc; bp = ff; }
    }
    cost = bc; ph = bp;
}

// window: m edges with steps s[0..m-1], labels c[i] = 1 for C
static bool excluded(const int *s, const int *c, int m) {
    P3 pts[16]; pts[0] = {{0, 0, 0}};
    for (int i = 0; i < m; i++) { pts[i + 1] = pts[i]; for (int k = 0; k < 3; k++) pts[i + 1].x[k] += D[s[i]][k]; }
    int nC = 0; long phC = 0, phE = 0;
    for (int i = 0; i < m; i++) {
        long e = edgephi(pts[i], pts[i + 1]);
        if (c[i]) { nC++; phC += e; } else phE += e;
    }
    int nE = m - nC;
    int dist = l1(pts[0], pts[m]);
    // (M) and its Phi tie-break
    if (nC - nE > dist) return true;
    if (nC > 0 && nC - nE == dist && canon_phi(pts[0], pts[m]) + phE < phC) return true;
    // (J) and its Phi tie-break
    if (nC >= 2) {
        // odd-degree vertices of the C-edges: vertex i has degree c[i-1] + c[i]
        std::vector<P3> T;
        for (int i = 0; i <= m; i++) {
            int dg = (i > 0 ? c[i - 1] : 0) + (i < m ? c[i] : 0);
            if (dg % 2 == 1) T.push_back(pts[i]);
        }
        long cost, f; min_pairing(T, cost, f);
        if (nC > cost) return true;
        if (nC == cost && f < phC) return true;
    }
    // (S): CC corner turning to a smaller phi increment
    if (m == 2 && c[0] && c[1] && s[0] != s[1] && phis(s[1]) < phis(s[0])) return true;
    return false;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: tmgen M OUTPREFIX\n"); return 2; }
    int M = atoi(argv[1]);
    int K = M - 1;
    if (K < 2 || K > 9) { fprintf(stderr, "M out of range\n"); return 2; }
    // enumerate legal states by extension (DFS over steps and labels with window checks)
    std::vector<uint64_t> keys;          // key: steps (3 bits each) | labels (1 bit each) << 32
    std::unordered_map<uint64_t, int32_t> idx;
    std::vector<int> s(K + 1), c(K + 1);
    std::vector<P3> pts(K + 2);
    // recursive lambda
    std::function<void(int)> rec;
    rec = [&](int d) {
        if (d == K) {
            uint64_t key = 0;
            for (int i = 0; i < K; i++) key |= (uint64_t)s[i] << (3 * i);
            for (int i = 0; i < K; i++) key |= (uint64_t)c[i] << (32 + i);
            idx.emplace(key, (int32_t)keys.size());
            keys.push_back(key);
            return;
        }
        for (int st = 0; st < 6; st++) {
            if (d > 0 && st == NEG[s[d - 1]]) continue;
            P3 v = pts[d]; for (int k = 0; k < 3; k++) v.x[k] += D[st][k];
            bool rep = false;
            for (int i = 0; i <= d; i++) if (l1(v, pts[i]) == 0) { rep = true; break; }
            if (rep) continue;
            pts[d + 1] = v; s[d] = st;
            for (int lb = 0; lb < 2; lb++) {
                c[d] = lb;
                bool bad = false;
                for (int j = 2; j <= d + 1 && !bad; j++) if (excluded(&s[d + 1 - j], &c[d + 1 - j], j)) bad = true;
                if (!bad) rec(d + 1);
            }
        }
    };
    pts[0] = {{0, 0, 0}};
    rec(0);
    fprintf(stderr, "M=%d states=%zu\n", M, keys.size());
    char fn[4096];
    snprintf(fn, sizeof fn, "%s.states", argv[2]);
    FILE *fs = fopen(fn, "w");
    for (uint64_t key : keys) {
        for (int i = 0; i < K; i++) fputc('0' + (int)((key >> (3 * i)) & 7), fs);
        fputc(' ', fs);
        for (int i = 0; i < K; i++) fputc(((key >> (32 + i)) & 1) ? 'C' : 'E', fs);
        fputc('\n', fs);
    }
    fclose(fs);
    snprintf(fn, sizeof fn, "%s.trans", argv[2]);
    FILE *ft = fopen(fn, "wb");
    long ntr = 0;
    std::vector<int> ss(M), cc(M);
    for (size_t i = 0; i < keys.size(); i++) {
        uint64_t key = keys[i];
        for (int k = 0; k < K; k++) { ss[k] = (key >> (3 * k)) & 7; cc[k] = (key >> (32 + k)) & 1; }
        P3 q[16]; q[0] = {{0, 0, 0}};
        for (int k = 0; k < K; k++) { q[k + 1] = q[k]; for (int a = 0; a < 3; a++) q[k + 1].x[a] += D[ss[k]][a]; }
        for (int st = 0; st < 6; st++) {
            if (st == NEG[ss[K - 1]]) continue;
            P3 v = q[K]; for (int a = 0; a < 3; a++) v.x[a] += D[st][a];
            bool rep = false;
            for (int k = 0; k <= K; k++) if (l1(v, q[k]) == 0) { rep = true; break; }
            if (rep) continue;
            ss[K] = st;
            for (int lb = 0; lb < 2; lb++) {
                cc[K] = lb;
                bool bad = false;
                for (int j = 2; j <= M && !bad; j++) if (excluded(&ss[M - j], &cc[M - j], j)) bad = true;
                if (bad) continue;
                uint64_t nk = 0;
                for (int k = 0; k < K; k++) nk |= (uint64_t)ss[k + 1] << (3 * k);
                for (int k = 0; k < K; k++) nk |= (uint64_t)cc[k + 1] << (32 + k);
                auto it = idx.find(nk);
                if (it == idx.end()) { fprintf(stderr, "missing successor state (bug)\n"); return 3; }
                int32_t a = (int32_t)i, b = it->second; uint8_t e = (uint8_t)(lb == 0);
                fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft);
                ntr++;
            }
        }
    }
    fclose(ft);
    fprintf(stderr, "transitions=%ld\n", ntr);
    printf("{\"M\": %d, \"states\": %zu, \"transitions\": %ld}\n", M, keys.size(), ntr);
    return 0;
}
