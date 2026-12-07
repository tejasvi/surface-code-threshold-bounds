// tm2d.cpp (2026-10-26): labelled failure paths on the bulk SQUARE lattice (code capacity,
// i.i.d. bit flips q = p, uniform matching weights), windows of 2..M edges, exclusion rules (M), (J), (S), (P).
// A 2D port of developer 2's d2/tmgen.cpp (sha256 0b1befa7...) and d2/tm_bulk2.py (sha256 6b13c7c7...): same rules,
// same file formats (so developer 2's verify_rows / mkcert / startsum can be reused), plus an in-memory power iteration.
//
// Failure path gamma (simple) in E xor C*, C* the Phi-minimal failing minimizer; E-labelled edges lie in E, C-labelled
// edges in C*. Windows sigma (sub-paths of 2..M edges) of the box part of gamma obey (uniform weights):
//   (M) n_C - n_E <= l1(ends)                     [else C* xor sigma xor geodesic is lighter]
//   (P_M) if equal and n_C > 0: Phi(canonical geodesic) + Phi(sigma_E) >= Phi(sigma_C)
//   (J) n_C <= min l1-cost perfect matching of the odd vertices of sigma_C
//   (P_J) if equal: min Phi over min-cost matchings (canonical geodesic per pair) >= Phi(sigma_C)
//   (S) a CC corner u-b-w with b = u + e1, w = b + e2 (e1, e2 perpendicular) needs phi(e2) > phi(e1)
// phi(x, y) = x + 9 y; Phi(edge) = phi(end1) + phi(end2) (twice the midpoint value).
// State = last K = M-1 steps (2 bits each) + labels; successor = one more step that is non-backtracking, does not
// revisit the last K+1 vertices, and whose windows of 2..M edges ending at the new vertex are not excluded.
//
// usage:
//   tm2d M stats
//   tm2d M lam p X                 power iteration, prints lambda and the Collatz-Wielandt bracket
//   tm2d M scan p1 p2 np           for np values of p in [p1, p2]: minimise the CW upper bound over X
//   tm2d M dump PREFIX             writes PREFIX.states and PREFIX.trans (developer 2's formats)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <climits>
#include <functional>
#include <string>

static const int D[4][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}};
static const int NEG[4] = {1, 0, 3, 2};
// rule options (env): TM2D_PHIY = y-coefficient of phi (default 9; 0 gives phi = x, which has a single seam on a
// torus); TM2D_NOS=1 drops (S); TM2D_NOP=1 drops (P_M), (P_J).
static long PHIY = 9;
static bool NOS = false, NOP = false;
static inline long phi2(int x, int y) { return (long)x + PHIY * (long)y; }
static inline long phis(int s) { return phi2(D[s][0], D[s][1]); }

struct P2 { int x, y; };
static inline int l1(const P2 &a, const P2 &b) { return std::abs(a.x - b.x) + std::abs(a.y - b.y); }
static inline long edgephi(const P2 &a, const P2 &b) { return phi2(a.x, a.y) + phi2(b.x, b.y); }

// minimum Phi over l1 geodesics from a to b: unit steps sorted by phi increment, ascending (exchange argument)
static long canon_phi(const P2 &a, const P2 &b) {
    int st[64]; int n = 0;
    int dx = b.x - a.x, dy = b.y - a.y;
    for (int k = 0; k < std::abs(dx); k++) st[n++] = dx > 0 ? 0 : 1;
    for (int k = 0; k < std::abs(dy); k++) st[n++] = dy > 0 ? 2 : 3;
    std::sort(st, st + n, [](int u, int v) { return phis(u) < phis(v); });
    long tot = 0; P2 x = a;
    for (int i = 0; i < n; i++) {
        P2 y = {x.x + D[st[i]][0], x.y + D[st[i]][1]};
        tot += edgephi(x, y); x = y;
    }
    return tot;
}

// SAFE rule set (env TM2D_SAFE=1), valid also for regions whose smooth sides are diagonal lines x - y = const (the
// rotated surface code, each sector embedded so that its smooth sides are x - y = const and its rough sides
// x + y = const):
//  - P_M, P_J use the least Phi over the geodesics whose (x - y)-profile stays within the range of the two endpoints
//    (such a geodesic never crosses a smooth side, and crossings of a rough side are realised through the boundary
//    vertex with at most the same length and the same Phi);
//  - S is applied only to corners whose flipped square bulges along +-(1,1), i.e. towards the rough sides.
static bool SAFE = false;
// least Phi (relative to a start at the origin) over monotone paths from 0 to (dx, dy) whose x - y stays in [lo, hi]
static long dp_minphi(int dx, int dy, int lo, int hi) {
    {
        int sx = dx >= 0 ? 1 : -1, sy = dy >= 0 ? 1 : -1, nx = std::abs(dx), ny = std::abs(dy);
        std::vector<long> best((nx + 1) * (ny + 1), LONG_MAX);
        best[0] = 0;
        for (int i = 0; i <= nx; i++)
            for (int j = 0; j <= ny; j++) {
                long cur = best[i * (ny + 1) + j];
                if (cur == LONG_MAX) continue;
                int x = sx * i, y = sy * j;
                if (i < nx) {
                    int x2 = x + sx, y2 = y;
                    if (x2 - y2 >= lo && x2 - y2 <= hi) {
                        long v = cur + phi2(x, y) + phi2(x2, y2);
                        long &t = best[(i + 1) * (ny + 1) + j]; if (v < t) t = v;
                    }
                }
                if (j < ny) {
                    int x2 = x, y2 = y + sy;
                    if (x2 - y2 >= lo && x2 - y2 <= hi) {
                        long v = cur + phi2(x, y) + phi2(x2, y2);
                        long &t = best[i * (ny + 1) + j + 1]; if (v < t) t = v;
                    }
                }
            }
        return best[nx * (ny + 1) + ny];   // LONG_MAX if no such path
    }
}
// Safe tie-break value: max of the least Phi over geodesics with x - y in [lo, hi + 1] and over those with x - y in
// [lo - 1, hi], where [lo, hi] is the range of the endpoints. In a region lo_R <= x - y <= hi_R containing both
// endpoints, with hi_R - lo_R larger than the window span, at least one of the two ranges lies inside, so a geodesic
// with Phi <= this value lies inside the region.
static long canon_phi_safe(const P2 &a, const P2 &b) {
    static std::unordered_map<long, long> memo;
    int dx = b.x - a.x, dy = b.y - a.y;
    int len = std::abs(dx) + std::abs(dy);
    long key = (long)(dx + 64) * 256 + (dy + 64);
    long rel;
    auto it = memo.find(key);
    if (it != memo.end()) rel = it->second;
    else {
        int lo = std::min(0, dx - dy), hi = std::max(0, dx - dy);
        long up = dp_minphi(dx, dy, lo, hi + 1), dn = dp_minphi(dx, dy, lo - 1, hi);
        if (up == LONG_MAX || dn == LONG_MAX) { fprintf(stderr, "no safe geodesic (impossible)\n"); exit(4); }
        rel = std::max(up, dn);
        memo.emplace(key, rel);
    }
    return rel + 2L * len * phi2(a.x, a.y);
}
static inline long canon_phi_rule(const P2 &a, const P2 &b) { return SAFE ? canon_phi_safe(a, b) : canon_phi(a, b); }

// (min cost, min Phi among min-cost perfect matchings), canonical geodesic per pair; bitmask DP over |T| <= 20
static void min_pairing(const std::vector<P2> &T, long &cost, long &ph) {
    int n = (int)T.size();
    if (n == 0) { cost = 0; ph = 0; return; }
    int N = 1 << n;
    std::vector<long> bc(N, LONG_MAX), bp(N, LONG_MAX);
    bc[0] = 0; bp[0] = 0;
    for (int m = 0; m < N; m++) {
        if (bc[m] == LONG_MAX) continue;
        int i = 0;
        while (i < n && (m >> i & 1)) i++;
        if (i == n) continue;
        for (int j = i + 1; j < n; j++) {
            if (m >> j & 1) continue;
            int m2 = m | (1 << i) | (1 << j);
            long c = bc[m] + l1(T[i], T[j]);
            long f = bp[m] + canon_phi_rule(T[i], T[j]);
            if (c < bc[m2] || (c == bc[m2] && f < bp[m2])) { bc[m2] = c; bp[m2] = f; }
        }
    }
    cost = bc[N - 1]; ph = bp[N - 1];
}

// window: m edges with steps s[0..m-1], labels c[i] = 1 for C
static bool excluded(const int *s, const int *c, int m) {
    P2 pts[40]; pts[0] = {0, 0};
    for (int i = 0; i < m; i++) pts[i + 1] = {pts[i].x + D[s[i]][0], pts[i].y + D[s[i]][1]};
    int nC = 0; long phC = 0, phE = 0;
    for (int i = 0; i < m; i++) {
        long e = edgephi(pts[i], pts[i + 1]);
        if (c[i]) { nC++; phC += e; } else phE += e;
    }
    int nE = m - nC;
    int dist = l1(pts[0], pts[m]);
    // (M) and (P_M)
    if (nC - nE > dist) return true;
    if (!NOP && nC > 0 && nC - nE == dist && canon_phi_rule(pts[0], pts[m]) + phE < phC) return true;
    // (J) and (P_J)
    if (nC >= 2) {
        std::vector<P2> T;
        for (int i = 0; i <= m; i++) {
            int dg = (i > 0 ? c[i - 1] : 0) + (i < m ? c[i] : 0);
            if (dg % 2 == 1) T.push_back(pts[i]);
        }
        long cost, f; min_pairing(T, cost, f);
        if (nC > cost) return true;
        if (!NOP && nC == cost && f < phC) return true;
    }
    // (S): CC corner turning to a smaller phi increment (SAFE: only if e2 - e1 = +-(1,1))
    if (!NOS && m == 2 && c[0] && c[1] && s[0] != s[1] && phis(s[1]) < phis(s[0])) {
        if (!SAFE) return true;
        int fx = D[s[1]][0] - D[s[0]][0], fy = D[s[1]][1] - D[s[0]][1];
        if (fx == fy) return true;      // flip vector +-(1,1): bulges towards a rough side
    }
    return false;
}

// ---- the editor's forced-disjointness rules (env TM2D_MPLUS=1; REVIEW_cc2d_v1.md), weight-only:
// (M+) delta = dist - (n_C - n_E) >= 0; if some monotone P' from v_s to v_e has 2 |P' cap (sigma_E u K_C)| > delta,
//      exclude (|C* xor sigma xor P'| = |C*| + delta - 2 |P' cap (C* xor sigma)|, and sigma_E u K_C is in C* xor sigma);
// (P_J+) in the tie n_C = cost: exclude if some min-cost matching has a pair with a geodesic through a K_C edge.
// K_C = C-edges of the walk BEFORE the window (known members of C* \ sigma_C). Needs the walk context.
static bool MPLUS = false;
static long ekey(const P2 &a, const P2 &b) {      // undirected edge key
    long ka = ((long)(a.x + 512) << 10) | (a.y + 512), kb = ((long)(b.x + 512) << 10) | (b.y + 512);
    return ka < kb ? (ka << 20) | kb : (kb << 20) | ka;
}
// max number of special edges on a monotone path from a to b
static int maxspecial(const P2 &a, const P2 &b, const std::vector<long> &sp) {
    int dx = b.x - a.x, dy = b.y - a.y, sx = dx >= 0 ? 1 : -1, sy = dy >= 0 ? 1 : -1, nx = std::abs(dx), ny = std::abs(dy);
    std::vector<int> best((nx + 1) * (ny + 1), -1); best[0] = 0;
    auto isp = [&](const P2 &u, const P2 &v) { long k = ekey(u, v); return std::find(sp.begin(), sp.end(), k) != sp.end() ? 1 : 0; };
    for (int i = 0; i <= nx; i++) for (int j = 0; j <= ny; j++) {
        int cur = best[i * (ny + 1) + j]; if (cur < 0) continue;
        P2 u = {a.x + sx * i, a.y + sy * j};
        if (i < nx) { P2 v = {u.x + sx, u.y}; int w = cur + isp(u, v); int &t = best[(i + 1) * (ny + 1) + j]; if (w > t) t = w; }
        if (j < ny) { P2 v = {u.x, u.y + sy}; int w = cur + isp(u, v); int &t = best[i * (ny + 1) + j + 1]; if (w > t) t = w; }
    }
    return best[nx * (ny + 1) + ny];
}
// plus-rules for the window = last j edges of the walk s[0..len-1]
static bool excluded_plus(const int *s, const int *c, int len, int j) {
    std::vector<P2> p(len + 1); p[0] = {0, 0};
    for (int i = 0; i < len; i++) p[i + 1] = {p[i].x + D[s[i]][0], p[i].y + D[s[i]][1]};
    int w0 = len - j;
    std::vector<long> spE, spK;          // sigma_E edges, K_C edges
    int nC = 0;
    for (int i = w0; i < len; i++) { if (c[i]) nC++; else spE.push_back(ekey(p[i], p[i + 1])); }
    for (int i = 0; i < w0; i++) if (c[i]) spK.push_back(ekey(p[i], p[i + 1]));
    int nE = j - nC;
    int dist = l1(p[w0], p[len]);
    int delta = dist - (nC - nE);
    if (delta >= 0 && !(spE.empty() && spK.empty())) {
        std::vector<long> sp = spE; sp.insert(sp.end(), spK.begin(), spK.end());
        if (2 * maxspecial(p[w0], p[len], sp) > delta) return true;
    }
    if (nC >= 2 && !spK.empty()) {
        std::vector<P2> T;
        for (int i = w0; i <= len; i++) {
            int dg = (i > w0 ? c[i - 1] : 0) + (i < len ? c[i] : 0);
            if (dg % 2 == 1) T.push_back(p[i]);
        }
        int n = (int)T.size(), N = 1 << n;
        std::vector<long> bc(N, LONG_MAX); std::vector<char> fl(N, 0);
        bc[0] = 0;
        for (int mm = 0; mm < N; mm++) {
            if (bc[mm] == LONG_MAX) continue;
            int i = 0; while (i < n && (mm >> i & 1)) i++;
            if (i == n) continue;
            for (int k = i + 1; k < n; k++) {
                if (mm >> k & 1) continue;
                int m2 = mm | (1 << i) | (1 << k);
                long cst = bc[mm] + l1(T[i], T[k]);
                char f = fl[mm] | (char)(maxspecial(T[i], T[k], spK) >= 1);
                if (cst < bc[m2]) { bc[m2] = cst; fl[m2] = f; }
                else if (cst == bc[m2]) fl[m2] |= f;
            }
        }
        if (nC == bc[N - 1] && fl[N - 1]) return true;
    }
    return false;
}

struct Graph {
    int M, K;
    std::vector<uint64_t> keys;
    std::vector<int64_t> off;   // CSR offsets, size n+1
    std::vector<int32_t> to;
    std::vector<uint8_t> isE;
};

static uint64_t mkkey(const int *s, const int *c, int K) {
    uint64_t key = 0;
    for (int i = 0; i < K; i++) key |= (uint64_t)s[i] << (2 * i);
    for (int i = 0; i < K; i++) key |= (uint64_t)c[i] << (32 + i);
    return key;
}

static void build(Graph &G, int M) {
    G.M = M; G.K = M - 1;
    int K = G.K;
    std::unordered_map<uint64_t, int32_t> idx;
    std::vector<int> s(K + 1), c(K + 1);
    std::vector<P2> pts(K + 2);
    // FAST mode (env TM2D_FAST=1): memo tables (2 bits per window: computed, excluded) for windows of length <= JT,
    // and in the transition loop only the window of length M is tested; the windows of length <= K ending at the
    // new vertex are exactly the windows of the successor state ending at its last vertex, which the state DFS has
    // tested, so "successor exists" is equivalent to them. The slow path (default) tests every window directly.
    const char *fe = getenv("TM2D_FAST");
    bool FAST = fe && fe[0] == '1' && !MPLUS;   // the plus rules depend on the walk context: slow path only
    int JT = std::min(9, M - 1);
    std::vector<std::vector<uint8_t>> memo(JT + 1);
    if (FAST) for (int j = 2; j <= JT; j++) memo[j].assign((size_t)1 << (3 * j - 2), 0);   // 4 entries per byte
    auto excl_memo = [&](const int *ws, const int *wc, int j) -> bool {
        if (!FAST || j > JT) return excluded(ws, wc, j);
        size_t key = 0;
        for (int i = 0; i < j; i++) key = (key << 3) | ((size_t)ws[i] << 1) | (size_t)wc[i];
        uint8_t &byte = memo[j][key >> 2];
        int sh = (int)(key & 3) * 2;
        int val = (byte >> sh) & 3;
        if (val == 0) { val = excluded(ws, wc, j) ? 3 : 1; byte |= (uint8_t)(val << sh); }
        return val == 3;
    };
    std::function<void(int)> rec = [&](int d) {
        if (d == K) {
            uint64_t key = mkkey(s.data(), c.data(), K);
            idx.emplace(key, (int32_t)G.keys.size());
            G.keys.push_back(key);
            return;
        }
        for (int st = 0; st < 4; st++) {
            if (d > 0 && st == NEG[s[d - 1]]) continue;
            P2 v = {pts[d].x + D[st][0], pts[d].y + D[st][1]};
            bool rep = false;
            for (int i = 0; i <= d; i++) if (l1(v, pts[i]) == 0) { rep = true; break; }
            if (rep) continue;
            pts[d + 1] = v; s[d] = st;
            for (int lb = 0; lb < 2; lb++) {
                c[d] = lb;
                bool bad = false;
                for (int j = 2; j <= d + 1 && !bad; j++) if (excl_memo(&s[d + 1 - j], &c[d + 1 - j], j) || (MPLUS && excluded_plus(s.data(), c.data(), d + 1, j))) bad = true;
                if (!bad) rec(d + 1);
            }
        }
    };
    pts[0] = {0, 0};
    rec(0);
    size_t n = G.keys.size();
    G.off.assign(n + 1, 0);
    std::vector<int> ss(M), cc(M);
    for (size_t i = 0; i < n; i++) {
        uint64_t key = G.keys[i];
        for (int k = 0; k < K; k++) { ss[k] = (key >> (2 * k)) & 3; cc[k] = (key >> (32 + k)) & 1; }
        P2 q[40]; q[0] = {0, 0};
        for (int k = 0; k < K; k++) q[k + 1] = {q[k].x + D[ss[k]][0], q[k].y + D[ss[k]][1]};
        for (int st = 0; st < 4; st++) {
            if (st == NEG[ss[K - 1]]) continue;
            P2 v = {q[K].x + D[st][0], q[K].y + D[st][1]};
            bool rep = false;
            for (int k = 0; k <= K; k++) if (l1(v, q[k]) == 0) { rep = true; break; }
            if (rep) continue;
            ss[K] = st;
            for (int lb = 0; lb < 2; lb++) {
                cc[K] = lb;
                uint64_t nk = mkkey(&ss[1], &cc[1], K);
                if (FAST) {
                    auto it = idx.find(nk);
                    if (it == idx.end()) continue;              // some window of length <= K ending here is excluded
                    if (excluded(&ss[0], &cc[0], M)) continue;  // the window of length M
                    G.to.push_back(it->second);
                    G.isE.push_back((uint8_t)(lb == 0));
                    continue;
                }
                bool bad = false;
                for (int j = 2; j <= M && !bad; j++) if (excluded(&ss[M - j], &cc[M - j], j) || (MPLUS && excluded_plus(ss.data(), cc.data(), M, j))) bad = true;
                if (bad) continue;
                auto it = idx.find(nk);
                if (it == idx.end()) { fprintf(stderr, "missing successor state (bug)\n"); exit(3); }
                G.to.push_back(it->second);
                G.isE.push_back((uint8_t)(lb == 0));
            }
        }
        G.off[i + 1] = (int64_t)G.to.size();
    }
}

// power iteration on A v (A_ij = w(label) for transition i -> j); returns lambda estimate, CW bracket [lo, hi]
static std::vector<double> WARM;
static double TOL = 1e-13;
static void power(const Graph &G, double p, double X, double &lam, double &lo, double &hi, std::vector<double> *vout) {
    size_t n = G.keys.size();
    double wE = p * X, wC = (1 - p) / X;
    if (WARM.size() != n) WARM.assign(n, 1.0);
    std::vector<double> v = WARM, u(n);
    lam = 0;
    for (int it = 0; it < 20000; it++) {
        double mx = 0;
        for (size_t i = 0; i < n; i++) {
            double acc = 0;
            for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) acc += (G.isE[t] ? wE : wC) * v[G.to[t]];
            u[i] = acc; if (acc > mx) mx = acc;
        }
        double vmx = 0; for (size_t i = 0; i < n; i++) if (v[i] > vmx) vmx = v[i];
        double ln = mx / vmx;
        for (size_t i = 0; i < n; i++) u[i] /= mx;
        bool conv = (it > 20 && std::fabs(ln - lam) < TOL * ln);
        v.swap(u); lam = ln;
        if (conv) break;
    }
    lo = 1e300; hi = 0;
    for (size_t i = 0; i < n; i++) {
        double acc = 0;
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) acc += (G.isE[t] ? wE : wC) * v[G.to[t]];
        if (v[i] > 1e-280) { double r = acc / v[i]; if (r < lo) lo = r; if (r > hi) hi = r; }
    }
    for (size_t i = 0; i < n; i++) if (!(v[i] > 1e-280)) v[i] = 1e-280;
    WARM = v;
    if (vout) *vout = v;
}

static int GOLD = 40;
static double best_over_X(const Graph &G, double p, double &Xbest, double &lamb) {
    // golden-section search on log X in [0, log(1/sqrt(p)) + 0.5] for the CW upper bound
    double a = 0.0, b = std::log(1.0 / std::sqrt(p)) + 0.5;
    const double gr = (std::sqrt(5.0) - 1) / 2;
    double x1 = b - gr * (b - a), x2 = a + gr * (b - a);
    double l, lo, h1, h2;
    power(G, p, std::exp(x1), l, lo, h1, nullptr);
    power(G, p, std::exp(x2), l, lo, h2, nullptr);
    for (int it = 0; it < GOLD; it++) {
        if (h1 < h2) { b = x2; x2 = x1; h2 = h1; x1 = b - gr * (b - a); power(G, p, std::exp(x1), l, lo, h1, nullptr); }
        else { a = x1; x1 = x2; h1 = h2; x2 = a + gr * (b - a); power(G, p, std::exp(x2), l, lo, h2, nullptr); }
    }
    double xm = (a + b) / 2, hm;
    power(G, p, std::exp(xm), lamb, lo, hm, nullptr);
    Xbest = std::exp(xm);
    return hm;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: tm2d M stats|lam|scan|dump ...\n"); return 2; }
    int M = atoi(argv[1]);
    if (M < 2 || M > 16) { fprintf(stderr, "M out of range\n"); return 2; }
    std::string mode = argv[2];
    { const char *sf = getenv("TM2D_SAFE"); SAFE = sf && sf[0] == '1'; }
    { const char *e = getenv("TM2D_PHIY"); if (e) PHIY = atol(e); }
    { const char *e = getenv("TM2D_NOS"); NOS = e && e[0] == '1'; }
    { const char *e = getenv("TM2D_NOP"); NOP = e && e[0] == '1'; }
    { const char *e = getenv("TM2D_MPLUS"); MPLUS = e && e[0] == '1'; if (MPLUS) fprintf(stderr, "plus rules (M+), (P_J+) on\n"); }
    fprintf(stderr, "phi = x + %ld y; S %s; P %s\n", PHIY, NOS ? "off" : "on", NOP ? "off" : "on");
    fprintf(stderr, "rules: %s\n", SAFE ? "SAFE (rotated-code valid)" : "FULL");
    Graph G;
    build(G, M);
    fprintf(stderr, "M=%d states=%zu transitions=%zu\n", M, G.keys.size(), G.to.size());
    if (mode == "stats") {
        printf("{\"M\": %d, \"states\": %zu, \"transitions\": %zu}\n", M, G.keys.size(), G.to.size());
    } else if (mode == "lam") {
        double p = atof(argv[3]), X = atof(argv[4]), lam, lo, hi;
        power(G, p, X, lam, lo, hi, nullptr);
        printf("{\"M\": %d, \"p\": %.6f, \"X\": %.6f, \"lam\": %.10f, \"cw_lo\": %.10f, \"cw_hi\": %.10f}\n",
               M, p, X, lam, lo, hi);
    } else if (mode == "scan") {
        double p1 = atof(argv[3]), p2 = atof(argv[4]); int np = atoi(argv[5]);
        if (argc > 6) GOLD = atoi(argv[6]);
        if (argc > 7) TOL = atof(argv[7]);
        for (int k = 0; k < np; k++) {
            double p = np > 1 ? p1 + (p2 - p1) * k / (np - 1) : p1;
            double X, lam;
            double hi = best_over_X(G, p, X, lam);
            printf("{\"M\": %d, \"states\": %zu, \"p\": %.6f, \"X\": %.6f, \"lam\": %.10f, \"cw_hi\": %.10f}\n",
                   M, G.keys.size(), p, X, lam, hi);
            fflush(stdout);
        }
    } else if (mode == "cert") {
        // tm2d M cert p X lamcert eps bits PREFIX: H = ceil(2^bits * (v + eps g) / max(v + eps g)), with v the Perron
        // vector (max 1) and g = sum_{k=0}^{N} (A/lamcert)^k 1 (padding for states whose continuations die out).
        // If rho(A) < lamcert, then A g = lamcert (g - 1 + (A/lamcert)^{N+1} 1), so the rows gain slack from the -1.
        // Writes PREFIX.H (int64 LE), PREFIX.states, PREFIX.trans; prints a float pre-check of all rows.
        double p = atof(argv[3]), X = atof(argv[4]), lc = atof(argv[5]), eps = atof(argv[6]);
        int bits = atoi(argv[7]);
        std::string pre = argv[8];
        size_t n = G.keys.size();
        double wE = p * X, wC = (1 - p) / X;
        double lam, lo, hi;
        std::vector<double> v;
        power(G, p, X, lam, lo, hi, &v);
        if (!(hi < lc)) {
            printf("{\"M\": %d, \"p\": %.8f, \"X\": %.8f, \"perron\": %.12f, \"cw_hi\": %.12f, \"lamcert\": %.8f, "
                   "\"abort\": \"cw_hi >= lamcert\"}\n", M, p, X, lam, hi, lc);
            return 5;
        }
        double vmx = 0; for (double z : v) vmx = std::max(vmx, z);
        for (auto &z : v) z /= vmx;
        std::vector<double> x(n, 1.0), y(n), g(n, 1.0);
        int N = 0;
        for (; N < 200000; N++) {
            double mx = 0;
            for (size_t i = 0; i < n; i++) {
                double acc = 0;
                for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) acc += (G.isE[t] ? wE : wC) * x[G.to[t]];
                y[i] = acc / lc; if (y[i] > mx) mx = y[i];
            }
            x.swap(y);
            for (size_t i = 0; i < n; i++) g[i] += x[i];
            if (mx < 1e-3) break;   // (A/lamcert)^{N+1} 1 <= 1e-3 < 1 suffices for the slack argument
        }
        double gmx = 0; for (double z : g) gmx = std::max(gmx, z);
        std::vector<double> h(n);
        double hmx = 0;
        for (size_t i = 0; i < n; i++) { h[i] = v[i] + eps * g[i] / gmx; hmx = std::max(hmx, h[i]); }
        std::vector<int64_t> H(n);
        double scale = std::ldexp(1.0, bits);
        int64_t Hmin = INT64_MAX, Hmax = 0;
        for (size_t i = 0; i < n; i++) {
            double z = std::ceil(h[i] / hmx * scale);
            if (z < 1) z = 1;
            H[i] = (int64_t)z; Hmin = std::min(Hmin, H[i]); Hmax = std::max(Hmax, H[i]);
        }
        double worst = 0; long bad = 0;
        for (size_t i = 0; i < n; i++) {
            double acc = 0;
            for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) acc += (G.isE[t] ? wE : wC) * (double)H[G.to[t]];
            double r = acc / (double)H[i];
            if (r > worst) worst = r;
            if (acc > lc * (double)H[i]) bad++;
        }
        FILE *fh = fopen((pre + ".H").c_str(), "wb");
        fwrite(H.data(), 8, n, fh); fclose(fh);
        FILE *fs = fopen((pre + ".states").c_str(), "w");
        int K = G.K;
        for (uint64_t key : G.keys) {
            for (int i = 0; i < K; i++) fputc('0' + (int)((key >> (2 * i)) & 3), fs);
            fputc(' ', fs);
            for (int i = 0; i < K; i++) fputc(((key >> (32 + i)) & 1) ? 'C' : 'E', fs);
            fputc('\n', fs);
        }
        fclose(fs);
        FILE *ft = fopen((pre + ".trans").c_str(), "wb");
        for (size_t i = 0; i < n; i++)
            for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) {
                int32_t a = (int32_t)i, b = G.to[t]; uint8_t e = G.isE[t];
                fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft);
            }
        fclose(ft);
        printf("{\"M\": %d, \"states\": %zu, \"transitions\": %zu, \"p\": %.8f, \"X\": %.8f, \"perron\": %.12f, "
               "\"cw_hi\": %.12f, \"lamcert\": %.8f, \"padN\": %d, \"eps\": %g, \"bits\": %d, \"H_min\": %lld, "
               "\"H_max\": %lld, \"float_max_row_ratio\": %.12f, \"float_rows_violated\": %ld}\n",
               M, n, G.to.size(), p, X, lam, hi, lc, N, eps, bits, (long long)Hmin, (long long)Hmax, worst, bad);
    } else if (mode == "dump") {
        std::string pre = argv[3];
        FILE *fs = fopen((pre + ".states").c_str(), "w");
        int K = G.K;
        for (uint64_t key : G.keys) {
            for (int i = 0; i < K; i++) fputc('0' + (int)((key >> (2 * i)) & 3), fs);
            fputc(' ', fs);
            for (int i = 0; i < K; i++) fputc(((key >> (32 + i)) & 1) ? 'C' : 'E', fs);
            fputc('\n', fs);
        }
        fclose(fs);
        FILE *ft = fopen((pre + ".trans").c_str(), "wb");
        for (size_t i = 0; i < G.keys.size(); i++)
            for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) {
                int32_t a = (int32_t)i, b = G.to[t]; uint8_t e = G.isE[t];
                fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft);
            }
        fclose(ft);
        printf("{\"M\": %d, \"states\": %zu, \"transitions\": %zu, \"prefix\": \"%s\"}\n", M, G.keys.size(),
               G.to.size(), pre.c_str());
    }
    return 0;
}
