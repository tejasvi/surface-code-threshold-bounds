// tm2d_aug.cpp (2026-10-26): certificate for the ROTATED surface code with the FULL rules in the
// bulk and region-aware rules near the one smooth side towards which the canonical choices bulge.
//
// Geometry (rotgraph_check.py): one sector of the rotated code is Z^2 restricted to
//   R = { s_lo <= x - y <= s_hi (smooth sides), r_lo <= x + y <= r_hi (rough sides) },
// all lattice edges inside R, half-edges across the rough lines. With phi(x, y) = x + 9y every canonical choice of
// rules (S), (P_M), (P_J) bulges towards larger x - y, so those rules are valid near the smooth side x - y = s_lo
// and near the rough sides (crossings realised through the boundary vertex), but not near x - y = s_hi ("top").
// Near-top states carry the height h = s_hi - (x - y)(head) >= 0 exactly for h < HC. Their exclusion tests are
// region-aware: (M), (J) unchanged; (P_M), (P_J) use the least Phi over geodesics staying at height >= 0; (S) only if
// the flipped corner is at height >= 0. For h >= HC the full rules hold (HC >= 24 so that every window and every
// alternative of a state at height >= HC - 9 lies at height >= 0 with room), and the potential is H_bulk.
//
// Potential: H(sigma, h) = H_bulk(sigma) for h >= HC; for h < HC, G = minimal solution of
// G = (A_nn G + A_nf H_bulk) / lam, plus eps * padding. Rows to check (exactly, u128):
//   near rows (h < HC); interface rows (h = HC: up-steps go to (sigma', HC-1) with G); bulk rows (h > HC) are the
//   bulk certificate's rows (checked separately with verify_rows).
// usage: tm2d_aug M HC p X lam eps bits PREFIX [nearonly]
//   writes PREFIX.Hbulk, PREFIX.near_states, PREFIX.aug_trans (sources: near states then interface states;
//   targets in the combined numbering [near | interface | bulk]), PREFIX.aug_H (H on the combined numbering),
//   and prints float and exact row checks.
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

typedef unsigned __int128 u128;
static const int D[4][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}};
static const int NEG[4] = {1, 0, 3, 2};
static const int DL2[4] = {1, -1, -1, 1};          // change of x - y per step
static inline long phi2(int x, int y) { return (long)x + 9L * (long)y; }
static inline long phis(int s) { return phi2(D[s][0], D[s][1]); }
struct P2 { int x, y; };
static inline int l1(const P2 &a, const P2 &b) { return std::abs(a.x - b.x) + std::abs(a.y - b.y); }
static inline long edgephi(const P2 &a, const P2 &b) { return phi2(a.x, a.y) + phi2(b.x, b.y); }
static const int CEIL_INF = 1000;

// least Phi over monotone paths from a to b whose points p satisfy (p.x - p.y) <= ceil; LONG_MAX if none
static long canon_phi_c(const P2 &a, const P2 &b, int ceil) {
    static std::unordered_map<uint64_t, long> memo;
    int c = std::min(ceil, 64);
    uint64_t key = ((uint64_t)(a.x + 128) << 40) | ((uint64_t)(a.y + 128) << 30) | ((uint64_t)(b.x + 128) << 20) |
                   ((uint64_t)(b.y + 128) << 10) | (uint64_t)(c + 256);
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    int dx = b.x - a.x, dy = b.y - a.y;
    int sx = dx >= 0 ? 1 : -1, sy = dy >= 0 ? 1 : -1, nx = std::abs(dx), ny = std::abs(dy);
    std::vector<long> best((nx + 1) * (ny + 1), LONG_MAX);
    if (a.x - a.y <= ceil) best[0] = 0;
    for (int i = 0; i <= nx; i++)
        for (int j = 0; j <= ny; j++) {
            long cur = best[i * (ny + 1) + j];
            if (cur == LONG_MAX) continue;
            int x = a.x + sx * i, y = a.y + sy * j;
            if (i < nx && (x + sx) - y <= ceil) {
                long v = cur + phi2(x, y) + phi2(x + sx, y);
                long &t = best[(i + 1) * (ny + 1) + j]; if (v < t) t = v;
            }
            if (j < ny && x - (y + sy) <= ceil) {
                long v = cur + phi2(x, y) + phi2(x, y + sy);
                long &t = best[i * (ny + 1) + j + 1]; if (v < t) t = v;
            }
        }
    long r = best[nx * (ny + 1) + ny];
    memo.emplace(key, r);
    return r;
}

static void min_pairing_c(const std::vector<P2> &T, int ceil, long &cost, long &ph) {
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
            long fp = canon_phi_c(T[i], T[j], ceil);
            long f = (fp == LONG_MAX || bp[m] == LONG_MAX) ? LONG_MAX : bp[m] + fp;
            if (c < bc[m2] || (c == bc[m2] && f < bp[m2])) { bc[m2] = c; bp[m2] = f; }
        }
    }
    cost = bc[N - 1]; ph = bp[N - 1];
}

// window (steps s[0..m-1], labels c) starting at the origin; ceil = largest allowed x - y relative to the start
// (the start vertex's height); CEIL_INF gives the full rules of tm2d.cpp.
static bool excluded_c(const int *s, const int *c, int m, int ceil) {
    P2 pts[40]; pts[0] = {0, 0};
    for (int i = 0; i < m; i++) pts[i + 1] = {pts[i].x + D[s[i]][0], pts[i].y + D[s[i]][1]};
    int nC = 0; long phC = 0, phE = 0;
    for (int i = 0; i < m; i++) {
        long e = edgephi(pts[i], pts[i + 1]);
        if (c[i]) { nC++; phC += e; } else phE += e;
    }
    int nE = m - nC;
    int dist = l1(pts[0], pts[m]);
    if (nC - nE > dist) return true;
    if (nC > 0 && nC - nE == dist) {
        long f = canon_phi_c(pts[0], pts[m], ceil);
        if (f != LONG_MAX && f + phE < phC) return true;
    }
    if (nC >= 2) {
        std::vector<P2> T;
        for (int i = 0; i <= m; i++) {
            int dg = (i > 0 ? c[i - 1] : 0) + (i < m ? c[i] : 0);
            if (dg % 2 == 1) T.push_back(pts[i]);
        }
        long cost, f; min_pairing_c(T, ceil, cost, f);
        if (nC > cost) return true;
        if (nC == cost && f != LONG_MAX && f < phC) return true;
    }
    if (m == 2 && c[0] && c[1] && s[0] != s[1] && phis(s[1]) < phis(s[0])) {
        P2 x = {pts[0].x + D[s[1]][0], pts[0].y + D[s[1]][1]};
        if (x.x - x.y <= ceil) return true;
    }
    return false;
}

static uint64_t mkkey(const int *s, const int *c, int K) {
    uint64_t key = 0;
    for (int i = 0; i < K; i++) key |= (uint64_t)s[i] << (2 * i);
    for (int i = 0; i < K; i++) key |= (uint64_t)c[i] << (32 + i);
    return key;
}

struct Bulk {
    int M, K;
    std::vector<uint64_t> keys;
    std::unordered_map<uint64_t, int32_t> idx;
    std::vector<int64_t> off; std::vector<int32_t> to; std::vector<uint8_t> isE, step;
};

static void build_bulk(Bulk &G, int M) {
    G.M = M; G.K = M - 1; int K = G.K;
    std::vector<int> s(K + 1), c(K + 1); std::vector<P2> pts(K + 2);
    std::function<void(int)> rec = [&](int d) {
        if (d == K) { uint64_t key = mkkey(s.data(), c.data(), K); G.idx.emplace(key, (int32_t)G.keys.size()); G.keys.push_back(key); return; }
        for (int st = 0; st < 4; st++) {
            if (d > 0 && st == NEG[s[d - 1]]) continue;
            P2 v = {pts[d].x + D[st][0], pts[d].y + D[st][1]};
            bool rep = false; for (int i = 0; i <= d; i++) if (l1(v, pts[i]) == 0) { rep = true; break; }
            if (rep) continue;
            pts[d + 1] = v; s[d] = st;
            for (int lb = 0; lb < 2; lb++) {
                c[d] = lb; bool bad = false;
                for (int j = 2; j <= d + 1 && !bad; j++) if (excluded_c(&s[d + 1 - j], &c[d + 1 - j], j, CEIL_INF)) bad = true;
                if (!bad) rec(d + 1);
            }
        }
    };
    pts[0] = {0, 0}; rec(0);
    size_t n = G.keys.size(); G.off.assign(n + 1, 0);
    std::vector<int> ss(M), cc(M);
    for (size_t i = 0; i < n; i++) {
        uint64_t key = G.keys[i];
        for (int k = 0; k < K; k++) { ss[k] = (key >> (2 * k)) & 3; cc[k] = (key >> (32 + k)) & 1; }
        P2 q[40]; q[0] = {0, 0};
        for (int k = 0; k < K; k++) q[k + 1] = {q[k].x + D[ss[k]][0], q[k].y + D[ss[k]][1]};
        for (int st = 0; st < 4; st++) {
            if (st == NEG[ss[K - 1]]) continue;
            P2 v = {q[K].x + D[st][0], q[K].y + D[st][1]};
            bool rep = false; for (int k = 0; k <= K; k++) if (l1(v, q[k]) == 0) { rep = true; break; }
            if (rep) continue;
            ss[K] = st;
            for (int lb = 0; lb < 2; lb++) {
                cc[K] = lb;
                uint64_t nk = mkkey(&ss[1], &cc[1], K);
                auto it = G.idx.find(nk);
                if (it == G.idx.end()) continue;
                if (excluded_c(&ss[0], &cc[0], M, CEIL_INF)) continue;
                G.to.push_back(it->second); G.isE.push_back((uint8_t)(lb == 0)); G.step.push_back((uint8_t)st);
            }
        }
        G.off[i + 1] = (int64_t)G.to.size();
    }
}

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: tm2d_aug M HC p X lam eps bits PREFIX\n"); return 2; }
    int M = atoi(argv[1]), HC = atoi(argv[2]);
    double p = atof(argv[3]), X = atof(argv[4]), lam = atof(argv[5]), eps = atof(argv[6]);
    int bits = atoi(argv[7]);
    std::string pre = argv[8];
    int K = M - 1;
    if (HC < 2 * K + 6) { fprintf(stderr, "HC too small\n"); return 2; }
    double wE = p * X, wC = (1 - p) / X;
    Bulk G; build_bulk(G, M);
    size_t nb = G.keys.size();
    fprintf(stderr, "bulk M=%d states=%zu transitions=%zu\n", M, nb, G.to.size());
    // ---- bulk potential: Perron vector + resolvent padding (as tm2d cert)
    std::vector<double> v(nb, 1.0), u(nb);
    double lamP = 0;
    for (int it = 0; it < 50000; it++) {
        double mx = 0;
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * v[G.to[t]]; u[i] = a; if (a > mx) mx = a; }
        double vmx = 0; for (double z : v) vmx = std::max(vmx, z);
        double ln = mx / vmx; for (auto &z : u) z /= mx;
        bool conv = it > 20 && std::fabs(ln - lamP) < 1e-13 * ln;
        v.swap(u); lamP = ln; if (conv) break;
    }
    std::vector<double> x(nb, 1.0), y(nb), g(nb, 1.0);
    for (int N = 0; N < 200000; N++) {
        double mx = 0;
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * x[G.to[t]]; y[i] = a / lam; if (y[i] > mx) mx = y[i]; }
        x.swap(y); for (size_t i = 0; i < nb; i++) g[i] += x[i];
        if (mx < 1e-3) break;
        if (N == 199999) { fprintf(stderr, "bulk padding did not converge\n"); return 5; }
    }
    double gmx = 0; for (double z : g) gmx = std::max(gmx, z);
    double vmx = 0; for (double z : v) vmx = std::max(vmx, z);
    std::vector<double> hb(nb); double hmx = 0;
    for (size_t i = 0; i < nb; i++) { hb[i] = v[i] / vmx + eps * g[i] / gmx; hmx = std::max(hmx, hb[i]); }
    double scale = std::ldexp(1.0, bits);
    std::vector<int64_t> Hb(nb);
    for (size_t i = 0; i < nb; i++) { double z = std::ceil(hb[i] / hmx * scale); Hb[i] = (int64_t)std::max(1.0, z); }
    fprintf(stderr, "bulk Perron %.12f\n", lamP);
    // ---- near states: DFS from start heights h0 in [0, HC + K]; keep (sigma, h) with head height h < HC
    std::unordered_map<uint64_t, int32_t> nidx;   // key: sigma key | (h << 48)
    std::vector<uint64_t> nkeys; std::vector<int> nh;
    {
        std::vector<int> s(K + 1), c(K + 1), ht(K + 2); std::vector<P2> pts(K + 2);
        std::function<void(int)> rec = [&](int d) {
            if (d == K) {
                int h = ht[K];
                if (h < HC) { uint64_t key = mkkey(s.data(), c.data(), K) | ((uint64_t)h << 48); if (!nidx.count(key)) { nidx.emplace(key, (int32_t)nkeys.size()); nkeys.push_back(key); nh.push_back(h); } }
                return;
            }
            for (int st = 0; st < 4; st++) {
                if (d > 0 && st == NEG[s[d - 1]]) continue;
                int h2 = ht[d] - DL2[st];
                if (h2 < 0) continue;
                P2 v2 = {pts[d].x + D[st][0], pts[d].y + D[st][1]};
                bool rep = false; for (int i = 0; i <= d; i++) if (l1(v2, pts[i]) == 0) { rep = true; break; }
                if (rep) continue;
                pts[d + 1] = v2; s[d] = st; ht[d + 1] = h2;
                for (int lb = 0; lb < 2; lb++) {
                    c[d] = lb; bool bad = false;
                    for (int j = 2; j <= d + 1 && !bad; j++) if (excluded_c(&s[d + 1 - j], &c[d + 1 - j], j, ht[d + 1 - j])) bad = true;
                    if (!bad) rec(d + 1);
                }
            }
        };
        for (int h0 = 0; h0 <= HC + K; h0++) { pts[0] = {0, 0}; ht[0] = h0; rec(0); }
    }
    size_t nn = nkeys.size();
    fprintf(stderr, "near states (h < %d): %zu\n", HC, nn);
    // ---- near transitions
    std::vector<int64_t> noff(nn + 1, 0); std::vector<int64_t> nto; std::vector<uint8_t> nE;   // target: >= 0 near, < 0 => bulk index -(1+b)
    {
        std::vector<int> ss(M), cc(M), ht(M + 1);
        for (size_t i = 0; i < nn; i++) {
            uint64_t key = nkeys[i]; int h = nh[i];
            for (int k = 0; k < K; k++) { ss[k] = (key >> (2 * k)) & 3; cc[k] = (key >> (32 + k)) & 1; }
            P2 q[40]; q[0] = {0, 0};
            for (int k = 0; k < K; k++) q[k + 1] = {q[k].x + D[ss[k]][0], q[k].y + D[ss[k]][1]};
            // heights of the state's vertices: head height h; vertex k height = h + ((x-y)(head) - (x-y)(q_k))
            int l2h = q[K].x - q[K].y;
            for (int k = 0; k <= K; k++) ht[k] = h + (l2h - (q[k].x - q[k].y));
            for (int st = 0; st < 4; st++) {
                if (st == NEG[ss[K - 1]]) continue;
                int h2 = h - DL2[st];
                if (h2 < 0) continue;
                P2 v2 = {q[K].x + D[st][0], q[K].y + D[st][1]};
                bool rep = false; for (int k = 0; k <= K; k++) if (l1(v2, q[k]) == 0) { rep = true; break; }
                if (rep) continue;
                ss[K] = st; ht[K + 1] = h2;
                for (int lb = 0; lb < 2; lb++) {
                    cc[K] = lb; bool bad = false;
                    for (int j = 2; j <= M && !bad; j++) if (excluded_c(&ss[M - j], &cc[M - j], j, ht[M - j])) bad = true;
                    if (bad) continue;
                    uint64_t sk = mkkey(&ss[1], &cc[1], K);
                    if (h2 < HC) {
                        auto it = nidx.find(sk | ((uint64_t)h2 << 48));
                        if (it == nidx.end()) { fprintf(stderr, "missing near successor (bug)\n"); return 3; }
                        nto.push_back(it->second);
                    } else {
                        auto it = G.idx.find(sk);
                        if (it == G.idx.end()) { fprintf(stderr, "missing bulk successor (bug)\n"); return 3; }
                        nto.push_back(-1 - (int64_t)it->second);
                    }
                    nE.push_back((uint8_t)(lb == 0));
                }
            }
            noff[i + 1] = (int64_t)nto.size();
        }
    }
    fprintf(stderr, "near transitions: %zu\n", nto.size());
    // ---- interface rows (h = HC): bulk transitions with up-steps redirected to (sigma', HC - 1)
    std::vector<int64_t> itarget(G.to.size());
    for (size_t i = 0; i < nb; i++)
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) {
            int st = G.step[t];
            if (DL2[st] == 1) {
                auto it = nidx.find(G.keys[G.to[t]] | ((uint64_t)(HC - 1) << 48));
                if (it == nidx.end()) { fprintf(stderr, "missing interface target (bug)\n"); return 3; }
                itarget[t] = it->second;
            } else itarget[t] = -1 - (int64_t)G.to[t];
        }
    // ---- G: minimal solution of G = (A_nn G + A_nf Hb)/lam, by iteration from 0; then padding on near states
    std::vector<double> Gv(nn, 0.0), Gn(nn), bvec(nn, 0.0);
    for (size_t i = 0; i < nn; i++) for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] < 0) bvec[i] += (nE[t] ? wE : wC) * (double)Hb[-1 - nto[t]];
    double rho_est = 0;
    int itG = 0;
    for (; itG < 200000; itG++) {
        double dmax = 0, gmax = 0;
        for (size_t i = 0; i < nn; i++) {
            double a = bvec[i];
            for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] >= 0) a += (nE[t] ? wE : wC) * Gv[nto[t]];
            Gn[i] = a / lam; dmax = std::max(dmax, Gn[i] - Gv[i]); gmax = std::max(gmax, Gn[i]);
        }
        Gv.swap(Gn);
        if (itG > 50 && dmax < 1e-12 * gmax) break;
        if (gmax > 1e300) { fprintf(stderr, "near system diverges (rho(A_nn) >= lam)\n"); return 6; }
    }
    // near padding: gpad = sum_k (A_nn/lam)^k 1, scaled to eps * min positive Hb
    std::vector<double> xn(nn, 1.0), yn(nn), gp(nn, 1.0);
    for (int N = 0; N < 200000; N++) {
        double mx = 0;
        for (size_t i = 0; i < nn; i++) { double a = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] >= 0) a += (nE[t] ? wE : wC) * xn[nto[t]]; yn[i] = a / lam; mx = std::max(mx, yn[i]); }
        xn.swap(yn); for (size_t i = 0; i < nn; i++) gp[i] += xn[i];
        if (mx < 1e-3) break;
        if (N == 199999) { fprintf(stderr, "near padding did not converge\n"); return 5; }
    }
    double hbmin = 1e300; for (auto z : Hb) hbmin = std::min(hbmin, (double)z);
    std::vector<int64_t> Gi(nn); double gimax = 0;
    for (size_t i = 0; i < nn; i++) { double z = std::ceil(Gv[i] + 1e-6 * hbmin * gp[i]) + 1; Gi[i] = (int64_t)z; gimax = std::max(gimax, z); }
    fprintf(stderr, "G iterations %d, max G %.4g (Hb max %.4g)\n", itG, gimax, scale);
    if (gimax > std::ldexp(1.0, 50)) { fprintf(stderr, "G too large for exact check\n"); return 7; }
    // ---- exact checks with integer weights: w_E = Pn Xn^2 Ld, w_C = (Pd-Pn) Xd^2 Ld, rhs = Ln Pd Xn Xd H
    // (use the rational values of p, X, lam given as decimal strings with at most 9 digits after the point)
    auto rat = [](const char *s, unsigned long long &num, unsigned long long &den) {
        num = 0; den = 1; bool frac = false;
        for (const char *c = s; *c; c++) { if (*c == '.') { frac = true; continue; } num = num * 10 + (*c - '0'); if (frac) den *= 10; }
    };
    unsigned long long Pn, Pd, Xn, Xd, Ln, Ld;
    rat(argv[3], Pn, Pd); rat(argv[4], Xn, Xd); rat(argv[5], Ln, Ld);
    u128 WE = (u128)Pn * Xn * Xn * Ld, WC = (u128)(Pd - Pn) * Xd * Xd * Ld, RC = (u128)Ln * Pd * Xn * Xd;
    auto Hval = [&](int64_t tgt) -> u128 { return tgt >= 0 ? (u128)Gi[tgt] : (u128)Hb[-1 - tgt]; };
    long bad_near = 0, bad_if = 0; double worst_near = 0, worst_if = 0;
    for (size_t i = 0; i < nn; i++) {
        u128 lhs = 0;
        for (int64_t t = noff[i]; t < noff[i + 1]; t++) lhs += (nE[t] ? WE : WC) * Hval(nto[t]);
        u128 rhs = RC * (u128)Gi[i];
        if (lhs > rhs) bad_near++;
        double q = (double)lhs / (double)rhs; if (q > worst_near) worst_near = q;
    }
    for (size_t i = 0; i < nb; i++) {
        u128 lhs = 0;
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) lhs += (G.isE[t] ? WE : WC) * Hval(itarget[t]);
        u128 rhs = RC * (u128)Hb[i];
        if (lhs > rhs) bad_if++;
        double q = (double)lhs / (double)rhs; if (q > worst_if) worst_if = q;
    }
    long bad_bulk = 0; double worst_bulk = 0;
    for (size_t i = 0; i < nb; i++) {
        u128 lhs = 0;
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) lhs += (G.isE[t] ? WE : WC) * (u128)Hb[G.to[t]];
        u128 rhs = RC * (u128)Hb[i];
        if (lhs > rhs) bad_bulk++;
        double q = (double)lhs / (double)rhs; if (q > worst_bulk) worst_bulk = q;
    }
    // ---- dump: combined numbering [near (nn) | interface (nb) | bulk (nb)]
    {
        FILE *fh = fopen((pre + ".aug_H").c_str(), "wb");
        fwrite(Gi.data(), 8, nn, fh); fwrite(Hb.data(), 8, nb, fh); fwrite(Hb.data(), 8, nb, fh); fclose(fh);
        FILE *ft = fopen((pre + ".aug_trans").c_str(), "wb");
        auto comb = [&](int64_t tgt) -> int32_t { return tgt >= 0 ? (int32_t)tgt : (int32_t)(nn + nb + (-1 - tgt)); };
        for (size_t i = 0; i < nn; i++) for (int64_t t = noff[i]; t < noff[i + 1]; t++) { int32_t a = (int32_t)i, b = comb(nto[t]); uint8_t e = nE[t]; fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft); }
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) { int32_t a = (int32_t)(nn + i), b = comb(itarget[t]); uint8_t e = G.isE[t]; fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft); }
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) { int32_t a = (int32_t)(nn + nb + i), b = (int32_t)(nn + nb + G.to[t]); uint8_t e = G.isE[t]; fwrite(&a, 4, 1, ft); fwrite(&b, 4, 1, ft); fwrite(&e, 1, 1, ft); }
        fclose(ft);
        FILE *fs = fopen((pre + ".near_states").c_str(), "w");
        for (size_t i = 0; i < nn; i++) {
            uint64_t key = nkeys[i];
            for (int k = 0; k < K; k++) fputc('0' + (int)((key >> (2 * k)) & 3), fs);
            fputc(' ', fs);
            for (int k = 0; k < K; k++) fputc(((key >> (32 + k)) & 1) ? 'C' : 'E', fs);
            fprintf(fs, " %d\n", nh[i]);
        }
        fclose(fs);
        FILE *fb = fopen((pre + ".bulk_states").c_str(), "w");
        for (size_t i = 0; i < nb; i++) {
            uint64_t key = G.keys[i];
            for (int k = 0; k < K; k++) fputc('0' + (int)((key >> (2 * k)) & 3), fb);
            fputc(' ', fb);
            for (int k = 0; k < K; k++) fputc(((key >> (32 + k)) & 1) ? 'C' : 'E', fb);
            fputc('\n', fb);
        }
        fclose(fb);
    }
    printf("{\"M\": %d, \"HC\": %d, \"p\": \"%s\", \"X\": \"%s\", \"lam\": \"%s\", \"bulk_states\": %zu, \"near_states\": %zu, "
           "\"near_transitions\": %zu, \"bulk_perron\": %.10f, \"G_iterations\": %d, \"rows_near_violated\": %ld, "
           "\"max_near\": %.9f, \"rows_interface_violated\": %ld, \"max_interface\": %.9f, \"rows_bulk_violated\": %ld, "
           "\"max_bulk\": %.9f, \"verdict\": \"%s\"}\n",
           M, HC, argv[3], argv[4], argv[5], nb, nn, nto.size(), lamP, itG, bad_near, worst_near, bad_if, worst_if,
           bad_bulk, worst_bulk, (bad_near == 0 && bad_if == 0 && bad_bulk == 0) ? "ALL ROWS HOLD" : "FAIL");
    return 0;
}
