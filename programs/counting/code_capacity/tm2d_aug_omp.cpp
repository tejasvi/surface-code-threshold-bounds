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
    static thread_local std::unordered_map<uint64_t, long> memo;   // thread-local: called from parallel loops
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


// ======================================================================================================================
// tm2d_aug_omp: OpenMP version of tm2d_aug's main (same mathematics; deterministic output independent of the number of
// threads: near states are numbered in sorted key order, transitions are built in two passes into fixed offsets, and
// every floating-point row sum is evaluated in a fixed order).
// usage: tm2d_aug_omp M HC p X lam eps bits PREFIX
//   writes PREFIX.aug_trans, PREFIX.aug_H (combined numbering [near | interface | bulk], verify_rows format),
//   PREFIX.near_keys (binary: uint64 sigma-key | (h << 48), sorted), PREFIX.bulk_states (text),
//   and prints the exact row checks and the start-sum totals (tot_by_c over max_h H, and H_min) as JSON.
#include <omp.h>
static inline int64_t find_sorted(const std::vector<uint64_t> &v, uint64_t key) {
    auto it = std::lower_bound(v.begin(), v.end(), key);
    if (it == v.end() || *it != key) return -1;
    return (int64_t)(it - v.begin());
}

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: tm2d_aug_omp M HC p X lam eps bits PREFIX\n"); return 2; }
    int M = atoi(argv[1]), HC = atoi(argv[2]);
    double p = atof(argv[3]), X = atof(argv[4]), lam = atof(argv[5]), eps = atof(argv[6]);
    int bits = atoi(argv[7]);
    std::string pre = argv[8];
    int K = M - 1;
    if (HC < 2 * K + 6) { fprintf(stderr, "HC too small\n"); return 2; }
    double wE = p * X, wC = (1 - p) / X;
    double t0 = omp_get_wtime();
    Bulk G; build_bulk(G, M);
    size_t nb = G.keys.size();
    fprintf(stderr, "[%.0fs] bulk M=%d states=%zu transitions=%zu threads=%d\n", omp_get_wtime() - t0, M, nb, G.to.size(), omp_get_max_threads());
    // ---- bulk potential (parallel power iteration and resolvent padding)
    std::vector<double> v(nb, 1.0), u(nb);
    double lamP = 0;
    for (int it = 0; it < 50000; it++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * v[G.to[t]]; u[i] = a; if (a > mx) mx = a; }
        double vmx = 0;
        #pragma omp parallel for schedule(static) reduction(max:vmx)
        for (size_t i = 0; i < nb; i++) if (v[i] > vmx) vmx = v[i];
        double ln = mx / vmx;
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < nb; i++) u[i] /= mx;
        bool conv = it > 20 && std::fabs(ln - lamP) < 1e-13 * ln;
        v.swap(u); lamP = ln; if (conv) break;
    }
    std::vector<double> x(nb, 1.0), y(nb), g(nb, 1.0);
    int padN = 0;
    for (; padN < 200000; padN++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * x[G.to[t]]; y[i] = a / lam; if (y[i] > mx) mx = y[i]; }
        x.swap(y);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < nb; i++) g[i] += x[i];
        if (mx < 1e-3) break;
        if (padN == 199999) { fprintf(stderr, "bulk padding did not converge\n"); return 5; }
    }
    double gmx = 0, vmx = 0;
    for (size_t i = 0; i < nb; i++) { gmx = std::max(gmx, g[i]); vmx = std::max(vmx, v[i]); }
    std::vector<double> hb(nb); double hmx = 0;
    for (size_t i = 0; i < nb; i++) { hb[i] = v[i] / vmx + eps * g[i] / gmx; hmx = std::max(hmx, hb[i]); }
    double scale = std::ldexp(1.0, bits);
    std::vector<int64_t> Hb(nb);
    for (size_t i = 0; i < nb; i++) { double z = std::ceil(hb[i] / hmx * scale); Hb[i] = (int64_t)std::max(1.0, z); }
    std::vector<double>().swap(v); std::vector<double>().swap(u); std::vector<double>().swap(x); std::vector<double>().swap(y); std::vector<double>().swap(g); std::vector<double>().swap(hb);
    fprintf(stderr, "[%.0fs] bulk Perron %.12f padN %d\n", omp_get_wtime() - t0, lamP, padN);
    // ---- near states: parallel DFS over start heights h0 in [0, HC + K]; keep head heights h < HC; sort keys
    int NH0 = HC + K + 1;
    std::vector<std::vector<uint64_t>> part(NH0);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int h0 = 0; h0 < NH0; h0++) {
        std::vector<int> s(K + 1), c(K + 1), ht(K + 2); std::vector<P2> pts(K + 2);
        std::vector<uint64_t> &out = part[h0];
        std::function<void(int)> rec = [&](int d) {
            if (d == K) { int h = ht[K]; if (h < HC) out.push_back(mkkey(s.data(), c.data(), K) | ((uint64_t)h << 48)); return; }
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
        pts[0] = {0, 0}; ht[0] = h0; rec(0);
    }
    std::vector<uint64_t> nkeys;
    { size_t tot = 0; for (auto &q : part) tot += q.size(); nkeys.reserve(tot); for (auto &q : part) { nkeys.insert(nkeys.end(), q.begin(), q.end()); std::vector<uint64_t>().swap(q); } }
    std::sort(nkeys.begin(), nkeys.end());
    size_t before = nkeys.size();
    nkeys.erase(std::unique(nkeys.begin(), nkeys.end()), nkeys.end());
    size_t nn = nkeys.size();
    fprintf(stderr, "[%.0fs] near states (h < %d): %zu (duplicates removed: %zu)\n", omp_get_wtime() - t0, HC, nn, before - nn);
    // ---- near transitions: pass 1 counts, pass 2 fills (target >= 0: near index; < 0: bulk index -(1+b))
    auto near_succ = [&](size_t i, std::vector<int64_t> *tgt, std::vector<uint8_t> *isE) -> int {
        uint64_t key = nkeys[i]; int h = (int)(key >> 48);
        int ss[40], cc[40], ht[41];
        for (int k = 0; k < K; k++) { ss[k] = (key >> (2 * k)) & 3; cc[k] = (key >> (32 + k)) & 1; }
        P2 q[40]; q[0] = {0, 0};
        for (int k = 0; k < K; k++) q[k + 1] = {q[k].x + D[ss[k]][0], q[k].y + D[ss[k]][1]};
        int l2h = q[K].x - q[K].y;
        for (int k = 0; k <= K; k++) ht[k] = h + (l2h - (q[k].x - q[k].y));
        int cnt = 0;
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
                int64_t target;
                if (h2 < HC) {
                    target = find_sorted(nkeys, sk | ((uint64_t)h2 << 48));
                    if (target < 0) { fprintf(stderr, "missing near successor (bug)\n"); exit(3); }
                } else {
                    auto it = G.idx.find(sk);
                    if (it == G.idx.end()) { fprintf(stderr, "missing bulk successor (bug)\n"); exit(3); }
                    target = -1 - (int64_t)it->second;
                }
                if (tgt) { tgt->push_back(target); isE->push_back((uint8_t)(lb == 0)); }
                cnt++;
            }
        }
        return cnt;
    };
    std::vector<int64_t> noff(nn + 1, 0);
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t i = 0; i < nn; i++) noff[i + 1] = near_succ(i, nullptr, nullptr);
    for (size_t i = 0; i < nn; i++) noff[i + 1] += noff[i];
    size_t ntr = (size_t)noff[nn];
    std::vector<int64_t> nto(ntr); std::vector<uint8_t> nE(ntr);
    #pragma omp parallel
    {
        std::vector<int64_t> tg; std::vector<uint8_t> ie; tg.reserve(16); ie.reserve(16);
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < nn; i++) {
            tg.clear(); ie.clear();
            near_succ(i, &tg, &ie);
            if ((int64_t)tg.size() != noff[i + 1] - noff[i]) { fprintf(stderr, "count mismatch (bug)\n"); exit(3); }
            for (size_t k = 0; k < tg.size(); k++) { nto[noff[i] + k] = tg[k]; nE[noff[i] + k] = ie[k]; }
        }
    }
    fprintf(stderr, "[%.0fs] near transitions: %zu\n", omp_get_wtime() - t0, ntr);
    // ---- interface targets
    std::vector<int64_t> itarget(G.to.size());
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t i = 0; i < nb; i++)
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) {
            int st = G.step[t];
            if (DL2[st] == 1) {
                int64_t f = find_sorted(nkeys, G.keys[G.to[t]] | ((uint64_t)(HC - 1) << 48));
                if (f < 0) { fprintf(stderr, "missing interface target (bug)\n"); exit(3); }
                itarget[t] = f;
            } else itarget[t] = -1 - (int64_t)G.to[t];
        }
    // ---- G: minimal solution of G = (A_nn G + A_nf Hb)/lam, iteration from 0 (Jacobi; deterministic)
    std::vector<double> Gv(nn, 0.0), Gn(nn), bvec(nn, 0.0);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nn; i++) { double a = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] < 0) a += (nE[t] ? wE : wC) * (double)Hb[-1 - nto[t]]; bvec[i] = a; }
    int itG = 0;
    for (; itG < 200000; itG++) {
        double dmax = 0, gmax = 0;
        #pragma omp parallel for schedule(static) reduction(max:dmax) reduction(max:gmax)
        for (size_t i = 0; i < nn; i++) {
            double a = bvec[i];
            for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] >= 0) a += (nE[t] ? wE : wC) * Gv[nto[t]];
            Gn[i] = a / lam; if (Gn[i] - Gv[i] > dmax) dmax = Gn[i] - Gv[i]; if (Gn[i] > gmax) gmax = Gn[i];
        }
        Gv.swap(Gn);
        if (itG > 50 && dmax < 1e-12 * gmax) break;
        if (gmax > 1e300) { fprintf(stderr, "near system diverges (rho(A_nn) >= lam)\n"); return 6; }
    }
    fprintf(stderr, "[%.0fs] G iterations %d\n", omp_get_wtime() - t0, itG);
    std::vector<double> xn(nn, 1.0), yn(nn), gp(nn, 1.0);
    int padNn = 0;
    for (; padNn < 200000; padNn++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nn; i++) { double a = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] >= 0) a += (nE[t] ? wE : wC) * xn[nto[t]]; yn[i] = a / lam; if (yn[i] > mx) mx = yn[i]; }
        xn.swap(yn);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < nn; i++) gp[i] += xn[i];
        if (mx < 1e-3) break;
        if (padNn == 199999) { fprintf(stderr, "near padding did not converge\n"); return 5; }
    }
    double hbmin = 1e300; for (auto z : Hb) hbmin = std::min(hbmin, (double)z);
    std::vector<int64_t> Gi(nn); double gimax = 0;
    #pragma omp parallel for schedule(static) reduction(max:gimax)
    for (size_t i = 0; i < nn; i++) { double z = std::ceil(Gv[i] + 1e-6 * hbmin * gp[i]) + 1; Gi[i] = (int64_t)z; if (z > gimax) gimax = z; }
    std::vector<double>().swap(Gn); std::vector<double>().swap(xn); std::vector<double>().swap(yn);
    fprintf(stderr, "[%.0fs] near padding %d, max G %.4g\n", omp_get_wtime() - t0, padNn, gimax);
    if (gimax > std::ldexp(1.0, 50)) { fprintf(stderr, "G too large for exact check\n"); return 7; }
    // ---- exact checks (u128)
    auto rat = [](const char *s, unsigned long long &num, unsigned long long &den) {
        num = 0; den = 1; bool frac = false;
        for (const char *c = s; *c; c++) { if (*c == '.') { frac = true; continue; } num = num * 10 + (*c - '0'); if (frac) den *= 10; }
    };
    unsigned long long Pn, Pd, Xn, Xd, Ln, Ld;
    rat(argv[3], Pn, Pd); rat(argv[4], Xn, Xd); rat(argv[5], Ln, Ld);
    u128 WE = (u128)Pn * Xn * Xn * Ld, WC = (u128)(Pd - Pn) * Xd * Xd * Ld, RC = (u128)Ln * Pd * Xn * Xd;
    auto Hval = [&](int64_t tgt) -> u128 { return tgt >= 0 ? (u128)Gi[tgt] : (u128)Hb[-1 - tgt]; };
    long bad_near = 0, bad_if = 0, bad_bulk = 0; double worst_near = 0, worst_if = 0, worst_bulk = 0;
    #pragma omp parallel for schedule(static) reduction(+:bad_near) reduction(max:worst_near)
    for (size_t i = 0; i < nn; i++) {
        u128 lhs = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) lhs += (nE[t] ? WE : WC) * Hval(nto[t]);
        u128 rhs = RC * (u128)Gi[i]; if (lhs > rhs) bad_near++;
        double q = (double)lhs / (double)rhs; if (q > worst_near) worst_near = q;
    }
    #pragma omp parallel for schedule(static) reduction(+:bad_if) reduction(max:worst_if)
    for (size_t i = 0; i < nb; i++) {
        u128 lhs = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) lhs += (G.isE[t] ? WE : WC) * Hval(itarget[t]);
        u128 rhs = RC * (u128)Hb[i]; if (lhs > rhs) bad_if++;
        double q = (double)lhs / (double)rhs; if (q > worst_if) worst_if = q;
    }
    #pragma omp parallel for schedule(static) reduction(+:bad_bulk) reduction(max:worst_bulk)
    for (size_t i = 0; i < nb; i++) {
        u128 lhs = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) lhs += (G.isE[t] ? WE : WC) * (u128)Hb[G.to[t]];
        u128 rhs = RC * (u128)Hb[i]; if (lhs > rhs) bad_bulk++;
        double q = (double)lhs / (double)rhs; if (q > worst_bulk) worst_bulk = q;
    }
    fprintf(stderr, "[%.0fs] exact checks done\n", omp_get_wtime() - t0);
    // ---- start-sum totals: for each sigma-key, max over h of H (near G and bulk Hb), grouped by number of C labels
    std::vector<std::pair<uint64_t, int64_t>> sh; sh.reserve(nn + nb);
    for (size_t i = 0; i < nn; i++) sh.push_back({nkeys[i] & ((1ULL << 48) - 1), Gi[i]});
    for (size_t i = 0; i < nb; i++) sh.push_back({G.keys[i], Hb[i]});
    std::sort(sh.begin(), sh.end());
    std::vector<u128> tot(K + 1, 0);
    size_t distinct = 0;
    for (size_t a = 0; a < sh.size();) {
        size_t b = a; int64_t mx = 0;
        while (b < sh.size() && sh[b].first == sh[a].first) { mx = std::max(mx, sh[b].second); b++; }
        int nc = __builtin_popcountll((sh[a].first >> 32) & ((1ULL << K) - 1));
        tot[nc] += (u128)mx; distinct++; a = b;
    }
    int64_t Hmin = INT64_MAX; for (auto z : Gi) Hmin = std::min(Hmin, z); for (auto z : Hb) Hmin = std::min(Hmin, z);
    // ---- dumps
    {
        FILE *fh = fopen((pre + ".aug_H").c_str(), "wb");
        fwrite(Gi.data(), 8, nn, fh); fwrite(Hb.data(), 8, nb, fh); fwrite(Hb.data(), 8, nb, fh); fclose(fh);
        FILE *fk = fopen((pre + ".near_keys").c_str(), "wb"); fwrite(nkeys.data(), 8, nn, fk); fclose(fk);
        FILE *ft = fopen((pre + ".aug_trans").c_str(), "wb");
        std::vector<unsigned char> buf; buf.reserve(9u << 22);
        auto put = [&](int32_t a, int32_t b, uint8_t e) {
            unsigned char r[9]; memcpy(r, &a, 4); memcpy(r + 4, &b, 4); r[8] = e;
            buf.insert(buf.end(), r, r + 9);
            if (buf.size() >= (9u << 22)) { fwrite(buf.data(), 1, buf.size(), ft); buf.clear(); }
        };
        auto comb = [&](int64_t tgt) -> int32_t { return tgt >= 0 ? (int32_t)tgt : (int32_t)(nn + nb + (-1 - tgt)); };
        for (size_t i = 0; i < nn; i++) for (int64_t t = noff[i]; t < noff[i + 1]; t++) put((int32_t)i, comb(nto[t]), nE[t]);
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) put((int32_t)(nn + i), comb(itarget[t]), G.isE[t]);
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) put((int32_t)(nn + nb + i), (int32_t)(nn + nb + G.to[t]), G.isE[t]);
        if (!buf.empty()) fwrite(buf.data(), 1, buf.size(), ft);
        fclose(ft);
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
           "\"max_bulk\": %.9f, \"verdict\": \"%s\", \"H_min\": %lld, \"distinct_walks\": %zu, \"tot_by_c\": [",
           M, HC, argv[3], argv[4], argv[5], nb, nn, ntr, lamP, itG, bad_near, worst_near, bad_if, worst_if, bad_bulk, worst_bulk,
           (bad_near == 0 && bad_if == 0 && bad_bulk == 0) ? "ALL ROWS HOLD" : "FAIL", (long long)Hmin, distinct);
    for (int c = 0; c <= K; c++) {
        // print u128 in decimal
        char s[64]; int n = 0; u128 z = tot[c]; if (z == 0) s[n++] = '0'; while (z > 0) { s[n++] = '0' + (int)(z % 10); z /= 10; }
        printf("\"");
        for (int k = n - 1; k >= 0; k--) putchar(s[k]);
        printf("\"%s", c < K ? ", " : "");
    }
    printf("], \"seconds\": %.0f}\n", omp_get_wtime() - t0);
    return 0;
}
