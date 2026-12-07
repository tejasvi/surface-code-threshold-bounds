// tm2d_seam.cpp (2026-10-26): seam-aware certificate for the TORIC code.
// Tie-break phi = x_rep (the representative x in [0, L)), so Phi(C) = sum over edges of x_rep(end1) + x_rep(end2) is a
// well-defined function on the torus with a single vertical seam (between x_rep = L-1 and 0). phi has no y-term: S is
// still generic (phi(+-x) = +-1 != 0 = phi(+-y)), and the least-Phi geodesic is unique (y-steps at the least column).
// Seam offset of a vertex: q = x_rep if x_rep < L/2, else x_rep - L (so the seam lies between q = -1 and q = 0), and
// phi_true(q) = q for q >= 0, L + q for q < 0. Exclusion tests use phi_true with L replaced by LSYM = 10^6. Every
// comparison has the form dA*L + dB with integer dA and |dB| < L0 := 4M(HC + M) + 1, so the outcomes are the same for
// every L >= L0: the rules hold for all tori with L >= max(L0, 2HC + 2M + 2).
// Windows entirely on one side of the seam get exactly the bulk rules with phi = x (= tm2d with TM2D_PHIY=0).
// States near the seam carry their head offset o in [-HC, HC-1], HC = K + M + 1. Far states (o >= HC or o <= -HC-1)
// use the bulk potential H_bulk. Rows checked exactly: near rows, right interface rows (o = HC; -x steps lead to
// (sigma', HC-1)), left interface rows (o = -HC-1; +x steps lead to (sigma', -HC)), bulk rows.
// usage: tm2d_seam M p X lam eps bits PREFIX     (OpenMP; deterministic output)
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
#include <omp.h>

typedef unsigned __int128 u128;
static const int D[4][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}};
static const int NEG[4] = {1, 0, 3, 2};
struct P2 { int x, y; };
static inline int l1(const P2 &a, const P2 &b) { return std::abs(a.x - b.x) + std::abs(a.y - b.y); }
static const long LSYM = 1000000;
static const int BIG = 100000;           // offset used for windows far from the seam (all on the right side)
static inline long phit(int q) { return q < 0 ? LSYM + q : q; }

// least true Phi over monotone paths from a to b (relative coordinates), seam offset of a vertex = o0 + x
static long canon_t(const P2 &a, const P2 &b, int o0) {
    static thread_local std::unordered_map<uint64_t, long> memo;
    int xlo = std::min(a.x, b.x), xhi = std::max(a.x, b.x);
    int oc = o0;
    if (o0 + xlo >= 0 || o0 + xhi < 0) oc = BIG;   // no straddle: canonical key (shift-invariant comparisons)
    uint64_t key = ((uint64_t)(a.x + 512) << 50) | ((uint64_t)(a.y + 512) << 40) | ((uint64_t)(b.x + 512) << 30) |
                   ((uint64_t)(b.y + 512) << 20) | (uint64_t)(oc + 512 > (1 << 20) - 1 ? (1 << 20) - 1 : oc + 512);
    auto it = memo.find(key);
    long shift = 0;
    if (oc == BIG) {
        // all vertices on one side: compute relative to a right-side base, then shift to the true value
        if (it == memo.end()) {
            long r = 0;
            int dx = b.x - a.x, dy = b.y - a.y, sx = dx >= 0 ? 1 : -1, sy = dy >= 0 ? 1 : -1, nx = std::abs(dx), ny = std::abs(dy);
            std::vector<long> best((nx + 1) * (ny + 1), LONG_MAX); best[0] = 0;
            for (int i = 0; i <= nx; i++) for (int j = 0; j <= ny; j++) {
                long cur = best[i * (ny + 1) + j]; if (cur == LONG_MAX) continue;
                int x = a.x + sx * i;
                if (i < nx) { long v = cur + (long)(BIG + x) + (long)(BIG + x + sx); long &t = best[(i + 1) * (ny + 1) + j]; if (v < t) t = v; }
                if (j < ny) { long v = cur + 2L * (BIG + x); long &t = best[i * (ny + 1) + j + 1]; if (v < t) t = v; }
            }
            r = best[nx * (ny + 1) + ny] - 2L * (nx + ny) * BIG;   // relative to phi = x with offset 0 at x = 0
            memo.emplace(key, r);
            it = memo.find(key);
        }
        // true value: each of the 2(nx+ny) endpoints contributes phit(o0 + x) = (side const) + o0 + x
        int n = l1(a, b);
        long sideconst = (o0 + xlo >= 0) ? 0 : LSYM;
        shift = 2L * n * (sideconst + o0);
        return it->second + shift;
    }
    if (it != memo.end()) return it->second;
    int dx = b.x - a.x, dy = b.y - a.y, sx = dx >= 0 ? 1 : -1, sy = dy >= 0 ? 1 : -1, nx = std::abs(dx), ny = std::abs(dy);
    std::vector<long> best((nx + 1) * (ny + 1), LONG_MAX); best[0] = 0;
    for (int i = 0; i <= nx; i++) for (int j = 0; j <= ny; j++) {
        long cur = best[i * (ny + 1) + j]; if (cur == LONG_MAX) continue;
        int x = a.x + sx * i;
        if (i < nx) { long v = cur + phit(o0 + x) + phit(o0 + x + sx); long &t = best[(i + 1) * (ny + 1) + j]; if (v < t) t = v; }
        if (j < ny) { long v = cur + 2 * phit(o0 + x); long &t = best[i * (ny + 1) + j + 1]; if (v < t) t = v; }
    }
    long r = best[nx * (ny + 1) + ny];
    memo.emplace(key, r);
    return r;
}

static void min_pairing_t(const std::vector<P2> &T, int o0, long &cost, long &ph) {
    int n = (int)T.size();
    if (n == 0) { cost = 0; ph = 0; return; }
    int N = 1 << n;
    std::vector<long> bc(N, LONG_MAX), bp(N, LONG_MAX);
    bc[0] = 0; bp[0] = 0;
    for (int m = 0; m < N; m++) {
        if (bc[m] == LONG_MAX) continue;
        int i = 0; while (i < n && (m >> i & 1)) i++;
        if (i == n) continue;
        for (int j = i + 1; j < n; j++) {
            if (m >> j & 1) continue;
            int m2 = m | (1 << i) | (1 << j);
            long c = bc[m] + l1(T[i], T[j]);
            long f = bp[m] + canon_t(T[i], T[j], o0);
            if (c < bc[m2] || (c == bc[m2] && f < bp[m2])) { bc[m2] = c; bp[m2] = f; }
        }
    }
    cost = bc[N - 1]; ph = bp[N - 1];
}

// window starting at the origin; seam offset of a vertex = o0 + x (o0 = BIG for windows far from the seam)
static bool excluded_t(const int *s, const int *c, int m, int o0) {
    P2 pts[40]; pts[0] = {0, 0};
    for (int i = 0; i < m; i++) pts[i + 1] = {pts[i].x + D[s[i]][0], pts[i].y + D[s[i]][1]};
    int nC = 0; long phC = 0, phE = 0;
    for (int i = 0; i < m; i++) {
        long e = phit(o0 + pts[i].x) + phit(o0 + pts[i + 1].x);
        if (c[i]) { nC++; phC += e; } else phE += e;
    }
    int nE = m - nC;
    int dist = l1(pts[0], pts[m]);
    if (nC - nE > dist) return true;
    if (nC > 0 && nC - nE == dist && canon_t(pts[0], pts[m], o0) + phE < phC) return true;
    if (nC >= 2) {
        std::vector<P2> T;
        for (int i = 0; i <= m; i++) { int dg = (i > 0 ? c[i - 1] : 0) + (i < m ? c[i] : 0); if (dg % 2 == 1) T.push_back(pts[i]); }
        long cost, f; min_pairing_t(T, o0, cost, f);
        if (nC > cost) return true;
        if (nC == cost && f < phC) return true;
    }
    if (m == 2 && c[0] && c[1] && s[0] != s[1]) {
        // S: exclude iff phi(x) < phi(b), x = u + e2 the fourth corner, b = pts[1]
        P2 x = {pts[0].x + D[s[1]][0], pts[0].y + D[s[1]][1]};
        if (phit(o0 + x.x) < phit(o0 + pts[1].x)) return true;
    }
    return false;
}

static uint64_t mkkey(const int *s, const int *c, int K) {
    uint64_t key = 0;
    for (int i = 0; i < K; i++) key |= (uint64_t)s[i] << (2 * i);
    for (int i = 0; i < K; i++) key |= (uint64_t)c[i] << (32 + i);
    return key;
}
static inline int64_t find_sorted(const std::vector<uint64_t> &v, uint64_t key) {
    auto it = std::lower_bound(v.begin(), v.end(), key);
    if (it == v.end() || *it != key) return -1;
    return (int64_t)(it - v.begin());
}
static inline uint64_t nkey(uint64_t sk, int o) { return sk | ((uint64_t)(o + 1024) << 48); }

struct Bulk { std::vector<uint64_t> keys; std::unordered_map<uint64_t, int32_t> idx; std::vector<int64_t> off; std::vector<int32_t> to; std::vector<uint8_t> isE, step; };

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: tm2d_seam M p X lam eps bits PREFIX\n"); return 2; }
    int M = atoi(argv[1]);
    double p = atof(argv[2]), X = atof(argv[3]), lam = atof(argv[4]), eps = atof(argv[5]);
    int bits = atoi(argv[6]);
    std::string pre = argv[7];
    int K = M - 1, HC = K + M + 1;
    long L0 = 4L * M * (HC + M) + 1;
    double wE = p * X, wC = (1 - p) / X;
    double t0 = omp_get_wtime();
    // ---- bulk graph with phi = x (windows far from the seam: o0 = BIG)
    Bulk G;
    {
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
                    for (int j = 2; j <= d + 1 && !bad; j++) if (excluded_t(&s[d + 1 - j], &c[d + 1 - j], j, BIG)) bad = true;
                    if (!bad) rec(d + 1);
                }
            }
        };
        pts[0] = {0, 0}; rec(0);
        size_t n = G.keys.size(); G.off.assign(n + 1, 0);
        int ss[40], cc[40];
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
                    auto it = G.idx.find(mkkey(&ss[1], &cc[1], K));
                    if (it == G.idx.end()) continue;
                    if (excluded_t(&ss[0], &cc[0], M, BIG)) continue;
                    G.to.push_back(it->second); G.isE.push_back((uint8_t)(lb == 0)); G.step.push_back((uint8_t)st);
                }
            }
            G.off[i + 1] = (int64_t)G.to.size();
        }
    }
    size_t nb = G.keys.size();
    fprintf(stderr, "[%.0fs] bulk (phi = x) M=%d states=%zu transitions=%zu threads=%d HC=%d L0=%ld\n", omp_get_wtime() - t0, M, nb, G.to.size(), omp_get_max_threads(), HC, L0);
    // ---- bulk potential
    std::vector<double> v(nb, 1.0), u(nb); double lamP = 0;
    for (int it = 0; it < 50000; it++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * v[G.to[t]]; u[i] = a; if (a > mx) mx = a; }
        double vmx = 0; for (size_t i = 0; i < nb; i++) vmx = std::max(vmx, v[i]);
        double ln = mx / vmx;
        for (size_t i = 0; i < nb; i++) u[i] /= mx;
        bool conv = it > 20 && std::fabs(ln - lamP) < 1e-13 * ln;
        v.swap(u); lamP = ln; if (conv) break;
    }
    if (!(lamP < lam)) { fprintf(stderr, "bulk Perron %.9f >= lam\n", lamP); return 5; }
    std::vector<double> x(nb, 1.0), y(nb), g(nb, 1.0);
    for (int N = 0; N < 200000; N++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nb; i++) { double a = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) a += (G.isE[t] ? wE : wC) * x[G.to[t]]; y[i] = a / lam; if (y[i] > mx) mx = y[i]; }
        x.swap(y); for (size_t i = 0; i < nb; i++) g[i] += x[i];
        if (mx < 1e-3) break;
        if (N == 199999) { fprintf(stderr, "bulk padding did not converge\n"); return 5; }
    }
    double gmx = 0, vmx = 0; for (size_t i = 0; i < nb; i++) { gmx = std::max(gmx, g[i]); vmx = std::max(vmx, v[i]); }
    std::vector<int64_t> Hb(nb); double hmx = 0;
    std::vector<double> hb(nb);
    for (size_t i = 0; i < nb; i++) { hb[i] = v[i] / vmx + eps * g[i] / gmx; hmx = std::max(hmx, hb[i]); }
    double scale = std::ldexp(1.0, bits);
    for (size_t i = 0; i < nb; i++) Hb[i] = (int64_t)std::max(1.0, std::ceil(hb[i] / hmx * scale));
    fprintf(stderr, "[%.0fs] bulk Perron %.12f\n", omp_get_wtime() - t0, lamP);
    // ---- near states: DFS from start offsets o0 in [-HC-K, HC-1+K]; keep head offsets in [-HC, HC-1]
    int NO = 2 * HC + 2 * K;
    std::vector<std::vector<uint64_t>> part(NO);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < NO; idx++) {
        int o0 = -HC - K + idx;
        std::vector<int> s(K + 1), c(K + 1); std::vector<P2> pts(K + 2);
        std::vector<uint64_t> &out = part[idx];
        std::function<void(int)> rec = [&](int d) {
            if (d == K) { int oh = o0 + pts[K].x; if (oh >= -HC && oh <= HC - 1) out.push_back(nkey(mkkey(s.data(), c.data(), K), oh)); return; }
            for (int st = 0; st < 4; st++) {
                if (d > 0 && st == NEG[s[d - 1]]) continue;
                P2 v2 = {pts[d].x + D[st][0], pts[d].y + D[st][1]};
                bool rep = false; for (int i = 0; i <= d; i++) if (l1(v2, pts[i]) == 0) { rep = true; break; }
                if (rep) continue;
                pts[d + 1] = v2; s[d] = st;
                for (int lb = 0; lb < 2; lb++) {
                    c[d] = lb; bool bad = false;
                    for (int j = 2; j <= d + 1 && !bad; j++) if (excluded_t(&s[d + 1 - j], &c[d + 1 - j], j, o0 + pts[d + 1 - j].x)) bad = true;
                    if (!bad) rec(d + 1);
                }
            }
        };
        pts[0] = {0, 0}; rec(0);
    }
    std::vector<uint64_t> nkeys;
    for (auto &q : part) { nkeys.insert(nkeys.end(), q.begin(), q.end()); std::vector<uint64_t>().swap(q); }
    std::sort(nkeys.begin(), nkeys.end());
    size_t before = nkeys.size();
    nkeys.erase(std::unique(nkeys.begin(), nkeys.end()), nkeys.end());
    size_t nn = nkeys.size();
    fprintf(stderr, "[%.0fs] near states: %zu (duplicates %zu)\n", omp_get_wtime() - t0, nn, before - nn);
    // ---- near transitions (two passes)
    auto near_succ = [&](size_t i, std::vector<int64_t> *tg, std::vector<uint8_t> *ie) -> int {
        uint64_t key = nkeys[i]; int o = (int)(key >> 48) - 1024;
        int ss[40], cc[40];
        for (int k = 0; k < K; k++) { ss[k] = (key >> (2 * k)) & 3; cc[k] = (key >> (32 + k)) & 1; }
        P2 q[41]; q[0] = {0, 0};
        for (int k = 0; k < K; k++) q[k + 1] = {q[k].x + D[ss[k]][0], q[k].y + D[ss[k]][1]};
        int cnt = 0;
        for (int st = 0; st < 4; st++) {
            if (st == NEG[ss[K - 1]]) continue;
            P2 v2 = {q[K].x + D[st][0], q[K].y + D[st][1]};
            bool rep = false; for (int k = 0; k <= K; k++) if (l1(v2, q[k]) == 0) { rep = true; break; }
            if (rep) continue;
            ss[K] = st; q[K + 1] = v2;
            int o2 = o + D[st][0];
            for (int lb = 0; lb < 2; lb++) {
                cc[K] = lb; bool bad = false;
                for (int j = 2; j <= M && !bad; j++) {
                    int st0 = M - j;   // first vertex of the window in the extended walk (vertices 0..M)
                    if (excluded_t(&ss[st0], &cc[st0], j, o + (q[st0].x - q[K].x))) bad = true;
                }
                if (bad) continue;
                uint64_t sk = mkkey(&ss[1], &cc[1], K);
                int64_t target;
                if (o2 >= -HC && o2 <= HC - 1) {
                    target = find_sorted(nkeys, nkey(sk, o2));
                    if (target < 0) { fprintf(stderr, "missing near successor (bug)\n"); exit(3); }
                } else {
                    auto it = G.idx.find(sk);
                    if (it == G.idx.end()) { fprintf(stderr, "missing bulk successor (bug) o2=%d\n", o2); exit(3); }
                    target = -1 - (int64_t)it->second;
                }
                if (tg) { tg->push_back(target); ie->push_back((uint8_t)(lb == 0)); }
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
        std::vector<int64_t> tg; std::vector<uint8_t> ie;
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < nn; i++) {
            tg.clear(); ie.clear(); near_succ(i, &tg, &ie);
            if ((int64_t)tg.size() != noff[i + 1] - noff[i]) { fprintf(stderr, "count mismatch (bug)\n"); exit(3); }
            for (size_t k = 0; k < tg.size(); k++) { nto[noff[i] + k] = tg[k]; nE[noff[i] + k] = ie[k]; }
        }
    }
    fprintf(stderr, "[%.0fs] near transitions: %zu\n", omp_get_wtime() - t0, ntr);
    // ---- interface targets: right (o = HC): -x steps -> (sigma', HC-1); left (o = -HC-1): +x steps -> (sigma', -HC)
    std::vector<int64_t> itR(G.to.size()), itL(G.to.size());
    #pragma omp parallel for schedule(dynamic, 4096)
    for (size_t i = 0; i < nb; i++)
        for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) {
            int st = G.step[t];
            uint64_t sk = G.keys[G.to[t]];
            if (st == 1) { int64_t f = find_sorted(nkeys, nkey(sk, HC - 1)); if (f < 0) { fprintf(stderr, "missing right interface target\n"); exit(3); } itR[t] = f; }
            else itR[t] = -1 - (int64_t)G.to[t];
            if (st == 0) { int64_t f = find_sorted(nkeys, nkey(sk, -HC)); if (f < 0) { fprintf(stderr, "missing left interface target\n"); exit(3); } itL[t] = f; }
            else itL[t] = -1 - (int64_t)G.to[t];
        }
    // ---- G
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
        if (gmax > 1e300) { fprintf(stderr, "near system diverges\n"); return 6; }
    }
    std::vector<double> xn(nn, 1.0), yn(nn), gp(nn, 1.0);
    for (int N = 0; N < 200000; N++) {
        double mx = 0;
        #pragma omp parallel for schedule(static) reduction(max:mx)
        for (size_t i = 0; i < nn; i++) { double a = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) if (nto[t] >= 0) a += (nE[t] ? wE : wC) * xn[nto[t]]; yn[i] = a / lam; if (yn[i] > mx) mx = yn[i]; }
        xn.swap(yn);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < nn; i++) gp[i] += xn[i];
        if (mx < 1e-3) break;
        if (N == 199999) { fprintf(stderr, "near padding did not converge\n"); return 5; }
    }
    double hbmin = 1e300; for (auto z : Hb) hbmin = std::min(hbmin, (double)z);
    std::vector<int64_t> Gi(nn); double gimax = 0;
    for (size_t i = 0; i < nn; i++) { double z = std::ceil(Gv[i] + 1e-6 * hbmin * gp[i]) + 1; Gi[i] = (int64_t)z; gimax = std::max(gimax, z); }
    fprintf(stderr, "[%.0fs] G iterations %d, max G %.4g\n", omp_get_wtime() - t0, itG, gimax);
    if (gimax > std::ldexp(1.0, 50)) { fprintf(stderr, "G too large\n"); return 7; }
    // ---- exact checks
    auto rat = [](const char *s, unsigned long long &num, unsigned long long &den) { num = 0; den = 1; bool fr = false; for (const char *c = s; *c; c++) { if (*c == '.') { fr = true; continue; } num = num * 10 + (*c - '0'); if (fr) den *= 10; } };
    unsigned long long Pn, Pd, Xn, Xd, Ln, Ld; rat(argv[2], Pn, Pd); rat(argv[3], Xn, Xd); rat(argv[4], Ln, Ld);
    u128 WE = (u128)Pn * Xn * Xn * Ld, WC = (u128)(Pd - Pn) * Xd * Xd * Ld, RC = (u128)Ln * Pd * Xn * Xd;
    auto Hval = [&](int64_t t) -> u128 { return t >= 0 ? (u128)Gi[t] : (u128)Hb[-1 - t]; };
    long bn = 0, bR = 0, bL = 0, bB = 0; double wn = 0, wR = 0, wL = 0, wB = 0;
    #pragma omp parallel for schedule(static) reduction(+:bn) reduction(max:wn)
    for (size_t i = 0; i < nn; i++) { u128 l = 0; for (int64_t t = noff[i]; t < noff[i + 1]; t++) l += (nE[t] ? WE : WC) * Hval(nto[t]); u128 r = RC * (u128)Gi[i]; if (l > r) bn++; double q = (double)l / (double)r; if (q > wn) wn = q; }
    #pragma omp parallel for schedule(static) reduction(+:bR) reduction(max:wR)
    for (size_t i = 0; i < nb; i++) { u128 l = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) l += (G.isE[t] ? WE : WC) * Hval(itR[t]); u128 r = RC * (u128)Hb[i]; if (l > r) bR++; double q = (double)l / (double)r; if (q > wR) wR = q; }
    #pragma omp parallel for schedule(static) reduction(+:bL) reduction(max:wL)
    for (size_t i = 0; i < nb; i++) { u128 l = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) l += (G.isE[t] ? WE : WC) * Hval(itL[t]); u128 r = RC * (u128)Hb[i]; if (l > r) bL++; double q = (double)l / (double)r; if (q > wL) wL = q; }
    #pragma omp parallel for schedule(static) reduction(+:bB) reduction(max:wB)
    for (size_t i = 0; i < nb; i++) { u128 l = 0; for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) l += (G.isE[t] ? WE : WC) * (u128)Hb[G.to[t]]; u128 r = RC * (u128)Hb[i]; if (l > r) bB++; double q = (double)l / (double)r; if (q > wB) wB = q; }
    // ---- start totals (max over offsets per sigma), H_min
    std::vector<std::pair<uint64_t, int64_t>> sh; sh.reserve(nn + nb);
    for (size_t i = 0; i < nn; i++) sh.push_back({nkeys[i] & ((1ULL << 48) - 1), Gi[i]});
    for (size_t i = 0; i < nb; i++) sh.push_back({G.keys[i], Hb[i]});
    std::sort(sh.begin(), sh.end());
    std::vector<u128> tot(K + 1, 0);
    for (size_t a = 0; a < sh.size();) { size_t b = a; int64_t mx = 0; while (b < sh.size() && sh[b].first == sh[a].first) { mx = std::max(mx, sh[b].second); b++; } tot[__builtin_popcountll((sh[a].first >> 32) & ((1ULL << K) - 1))] += (u128)mx; a = b; }
    int64_t Hmin = INT64_MAX; for (auto z : Gi) Hmin = std::min(Hmin, z); for (auto z : Hb) Hmin = std::min(Hmin, z);
    // ---- dumps: combined numbering [near | right-interface | left-interface | bulk]
    {
        FILE *fh = fopen((pre + ".seam_H").c_str(), "wb");
        fwrite(Gi.data(), 8, nn, fh); fwrite(Hb.data(), 8, nb, fh); fwrite(Hb.data(), 8, nb, fh); fwrite(Hb.data(), 8, nb, fh); fclose(fh);
        FILE *fk = fopen((pre + ".near_keys").c_str(), "wb"); fwrite(nkeys.data(), 8, nn, fk); fclose(fk);
        FILE *ft = fopen((pre + ".seam_trans").c_str(), "wb");
        std::vector<unsigned char> buf; buf.reserve(9u << 20);
        auto put = [&](int32_t a, int32_t b, uint8_t e) { unsigned char r[9]; memcpy(r, &a, 4); memcpy(r + 4, &b, 4); r[8] = e; buf.insert(buf.end(), r, r + 9); if (buf.size() >= (9u << 20)) { fwrite(buf.data(), 1, buf.size(), ft); buf.clear(); } };
        auto comb = [&](int64_t t) -> int32_t { return t >= 0 ? (int32_t)t : (int32_t)(nn + 3 * nb + 0 * 0 + (-1 - t) - 0) - (int32_t)0; };
        size_t baseB = nn + 2 * nb;
        auto combB = [&](int64_t t) -> int32_t { return t >= 0 ? (int32_t)t : (int32_t)(baseB + (-1 - t)); };
        (void)comb;
        for (size_t i = 0; i < nn; i++) for (int64_t t = noff[i]; t < noff[i + 1]; t++) put((int32_t)i, combB(nto[t]), nE[t]);
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) put((int32_t)(nn + i), combB(itR[t]), G.isE[t]);
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) put((int32_t)(nn + nb + i), combB(itL[t]), G.isE[t]);
        for (size_t i = 0; i < nb; i++) for (int64_t t = G.off[i]; t < G.off[i + 1]; t++) put((int32_t)(baseB + i), (int32_t)(baseB + G.to[t]), G.isE[t]);
        if (!buf.empty()) fwrite(buf.data(), 1, buf.size(), ft);
        fclose(ft);
        FILE *fb = fopen((pre + ".bulk_states").c_str(), "w");
        for (size_t i = 0; i < nb; i++) { uint64_t key = G.keys[i]; for (int k = 0; k < K; k++) fputc('0' + (int)((key >> (2 * k)) & 3), fb); fputc(' ', fb); for (int k = 0; k < K; k++) fputc(((key >> (32 + k)) & 1) ? 'C' : 'E', fb); fputc('\n', fb); }
        fclose(fb);
    }
    printf("{\"M\": %d, \"HC\": %d, \"L0\": %ld, \"p\": \"%s\", \"X\": \"%s\", \"lam\": \"%s\", \"bulk_states\": %zu, \"near_states\": %zu, \"near_transitions\": %zu, "
           "\"bulk_perron\": %.10f, \"G_iterations\": %d, \"viol_near\": %ld, \"max_near\": %.9f, \"viol_right\": %ld, \"max_right\": %.9f, "
           "\"viol_left\": %ld, \"max_left\": %.9f, \"viol_bulk\": %ld, \"max_bulk\": %.9f, \"verdict\": \"%s\", \"H_min\": %lld, \"tot_by_c\": [",
           M, HC, L0, argv[2], argv[3], argv[4], nb, nn, ntr, lamP, itG, bn, wn, bR, wR, bL, wL, bB, wB,
           (bn == 0 && bR == 0 && bL == 0 && bB == 0) ? "ALL ROWS HOLD" : "FAIL", (long long)Hmin);
    for (int c = 0; c <= K; c++) { char s[64]; int n = 0; u128 z = tot[c]; if (z == 0) s[n++] = '0'; while (z > 0) { s[n++] = '0' + (int)(z % 10); z /= 10; } printf("\""); for (int k = n - 1; k >= 0; k--) putchar(s[k]); printf("\"%s", c < K ? ", " : ""); }
    printf("], \"seconds\": %.0f}\n", omp_get_wtime() - t0);
    return 0;
}
