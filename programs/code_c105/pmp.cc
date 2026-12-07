// REDACTED_NAME pmp: a persistent PyMatching 2.4.0 matcher for one window graph (29 Oct 2026).
//
// Compiled together with PyMatching 2.4.0's own sparse_blossom sources (flooder, matcher, search, tracker; sdist
// pymatching-2.4.0.tar.gz, sha256 0c30dafa506b086f50d15530debd7b7b39228597d22c52d5ccd114bcbb0a2326).  PyMatching's
// driver directory needs stim and is not compiled; the few driver steps used here are restated below, following
// PyMatching 2.4.0 line by line:
//   - sparse_column_check_matrix_to_matching_graph (user_graph.pybind.cc): one UserGraph edge per column of H with one
//     or two ones (a single one = an edge to node nrows, which becomes the boundary), observable c for column c
//     (identity faults matrix), no virtual boundary node, merge strategy smallest-weight: columns on the same node
//     pair form ONE edge, created at the group's first column (whose endpoint order it keeps), whose weight and
//     observable are those of the group's smallest weight (a later column replaces it only if !(w >= current), so
//     ties keep the earliest column) - redone for every weight vector;
//   - UserGraph::get_edge_weight_normalising_constant, iter_discretized_edges, to_matching_or_search_graph_helper,
//     to_matching_graph, to_search_graph, to_mwpm (user_graph.cc / user_graph.h): integer weights
//     2 * round(w * (2^24 - 1) / max|w|) over the merged edges (2 * round(w) if every merged weight is an integer),
//     regular edges in UserGraph edge order, boundary edges after them in node order, negative weights through
//     MatchingGraph / SearchGraph's own bookkeeping;
//   - pm::decode_detection_events for more than 64 observables and process_timeline_until_completion
//     (mwpm_decoding.cc).
// pmp_decode rewrites the integer weights, the search graph's edge observables and the negative-weight bookkeeping
// of the existing graphs in place and resets the matcher (Mwpm::reset), instead of building new graphs for every
// syndrome.
#include <cmath>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "pymatching/sparse_blossom/matcher/mwpm.h"

namespace {

const pm::weight_int NUM_DISTINCT_WEIGHTS = 1 << (sizeof(pm::weight_int) * 8 - 8);  // user_graph.h
const pm::weight_int MAX_USER_EDGE_WEIGHT = NUM_DISTINCT_WEIGHTS - 1;                 // user_graph.h

struct Pmp {
    pm::Mwpm mwpm;
    size_t nrows = 0, ncols = 0, nnodes = 0;
    // UserGraph edges (after merging parallel columns), in UserGraph edge order = order of each group's first column
    std::vector<uint8_t> e_bnd;                     // 1 = boundary edge (u, nrows)
    std::vector<int64_t> e_u, e_v;                  // endpoints of the group's first column
    std::vector<int64_t> e_mb, e_me;                // its columns: mem[e_mb[k] .. e_me[k]), in column order
    std::vector<int64_t> mem;
    std::vector<uint32_t> e_su, e_sv;               // neighbour slots at u and v (boundary: 0 at u)
    std::vector<int64_t> reg, bnd;                  // regular edges in edge order; boundary edges in node order
    std::vector<double> e_w;                        // scratch: merged weight per edge
    std::vector<int64_t> e_c;                       // scratch: column carrying the merged weight (its observable)
    std::vector<uint64_t> det;
    std::vector<uint8_t> obs;
};

// UserGraph build with merge strategy smallest-weight: the merged weight and observable of every edge
void merge_columns(Pmp &P, const double *w) {
    for (size_t k = 0; k < P.e_u.size(); k++) {
        int64_t c0 = P.mem[(size_t)P.e_mb[k]];
        double wk = w[c0];
        for (int64_t j = P.e_mb[k] + 1; j < P.e_me[k]; j++) {
            int64_t c = P.mem[(size_t)j];
            if (!(w[c] >= wk)) {                    // merge_edge_or_boundary_edge: kept unless w >= current
                wk = w[c];
                c0 = c;
            }
        }
        P.e_w[k] = wk;
        P.e_c[k] = c0;
    }
}

// UserGraph::get_edge_weight_normalising_constant (no implied weights), over the merged edges
double normalising_constant(const Pmp &P) {
    double max_abs_weight = 0;
    bool all_integral_weight = true;
    for (double x : P.e_w) {
        if (std::abs(x) > max_abs_weight)
            max_abs_weight = std::abs(x);
        if (round(x) != x)
            all_integral_weight = false;
    }
    if (max_abs_weight > MAX_USER_EDGE_WEIGHT)
        throw std::invalid_argument(
            "maximum absolute edge weight of " + std::to_string(MAX_USER_EDGE_WEIGHT) + " exceeded.");
    if (all_integral_weight)
        return 1.0;
    pm::weight_int max_half_edge_weight = NUM_DISTINCT_WEIGHTS - 1;
    return (double)max_half_edge_weight / max_abs_weight;
}

// iter_discretized_edges: the discretised weight of one edge
inline pm::signed_weight_int discretise(double weight, double normalising_constant) {
    pm::signed_weight_int w = (pm::signed_weight_int)round(weight * normalising_constant);
    w *= 2;
    return w;
}

// process_timeline_until_completion (mwpm_decoding.cc)
void process_timeline_until_completion(pm::Mwpm &mwpm, const std::vector<uint64_t> &detection_events) {
    if (!mwpm.flooder.queue.empty()) {
        throw std::invalid_argument("!mwpm.flooder.queue.empty()");
    }
    mwpm.flooder.queue.cur_time = 0;

    if (mwpm.flooder.negative_weight_detection_events.empty()) {
        for (auto &detection : detection_events) {
            if (detection >= mwpm.flooder.graph.nodes.size())
                throw std::invalid_argument("detection event index out of range");
            if (detection + 1 > mwpm.flooder.graph.is_user_graph_boundary_node.size() ||
                !mwpm.flooder.graph.is_user_graph_boundary_node[detection])
                mwpm.create_detection_event(&mwpm.flooder.graph.nodes[detection]);
        }
    } else {
        for (auto &det : mwpm.flooder.negative_weight_detection_events) {
            mwpm.flooder.graph.nodes[det].radius_of_arrival = 1;
        }
        for (auto &detection : detection_events) {
            if (detection >= mwpm.flooder.graph.nodes.size())
                throw std::invalid_argument("detection event index out of range");
            if (!mwpm.flooder.graph.nodes[detection].radius_of_arrival) {
                if (detection + 1 > mwpm.flooder.graph.is_user_graph_boundary_node.size() ||
                    !mwpm.flooder.graph.is_user_graph_boundary_node[detection])
                    mwpm.create_detection_event(&mwpm.flooder.graph.nodes[detection]);
            } else {
                mwpm.flooder.graph.nodes[detection].radius_of_arrival = 0;
            }
        }
        for (auto &det : mwpm.flooder.negative_weight_detection_events) {
            if (mwpm.flooder.graph.nodes[det].radius_of_arrival) {
                mwpm.flooder.graph.nodes[det].radius_of_arrival = 0;
                mwpm.create_detection_event(&mwpm.flooder.graph.nodes[det]);
            }
        }
    }

    while (true) {
        auto event = mwpm.flooder.run_until_next_mwpm_notification();
        if (event.event_type == pm::NO_EVENT)
            break;
        mwpm.process_event(event);
    }

    if (mwpm.node_arena.allocated.size() != mwpm.node_arena.available.size()) {
        mwpm.reset();
        throw std::invalid_argument(
            "No perfect matching could be found. This likely means that the syndrome has odd "
            "parity in the support of a connected component without a boundary.");
    }
}

// shatter_blossoms_for_all_detection_events_and_extract_match_edges (mwpm_decoding.cc)
void shatter_and_extract_match_edges(pm::Mwpm &mwpm, const std::vector<uint64_t> &detection_events) {
    for (auto &i : detection_events) {
        if (mwpm.flooder.graph.nodes[i].region_that_arrived)
            mwpm.shatter_blossom_and_extract_match_edges(
                mwpm.flooder.graph.nodes[i].region_that_arrived_top, mwpm.flooder.match_edges);
    }
}

// pm::decode_detection_events, branch num_observables > 64, without edge correlations (mwpm_decoding.cc)
void decode_many_observables(
    pm::Mwpm &mwpm, const std::vector<uint64_t> &detection_events, uint8_t *obs_begin_ptr,
    pm::total_weight_int &weight) {
    process_timeline_until_completion(mwpm, detection_events);
    mwpm.flooder.match_edges.clear();
    shatter_and_extract_match_edges(mwpm, detection_events);
    if (!mwpm.flooder.negative_weight_detection_events.empty())
        shatter_and_extract_match_edges(mwpm, mwpm.flooder.negative_weight_detection_events);
    mwpm.extract_paths_from_match_edges(mwpm.flooder.match_edges, obs_begin_ptr, weight);
    for (auto &obs : mwpm.flooder.negative_weight_observables)
        *(obs_begin_ptr + obs) ^= 1;
    weight += mwpm.flooder.negative_weight_sum;
}

// Writes the discretised merged weights of w into both graphs, the merged observables into the search graph, and
// redoes the negative-weight bookkeeping, as to_matching_graph / to_search_graph would for new graphs built with w.
void set_weights(Pmp &P, const double *w) {
    merge_columns(P, w);
    double nc = normalising_constant(P);
    auto &g = P.mwpm.flooder.graph;
    auto &s = P.mwpm.search_flooder.graph;
    g.negative_weight_detection_events_set.clear();
    g.negative_weight_observables_set.clear();
    g.negative_weight_sum = 0;
    s.negative_weight_edges.clear();
    std::vector<size_t> ob(1);
    for (int64_t k : P.reg) {                          // MatchingGraph / SearchGraph::add_edge, edge order
        size_t u = (size_t)P.e_u[k], v = (size_t)P.e_v[k];
        uint32_t su = P.e_su[k], sv = P.e_sv[k];
        size_t c = (size_t)P.e_c[k];
        pm::signed_weight_int wi = discretise(P.e_w[k], nc);
        uint8_t mk = 0;
        if (wi < 0) {
            ob[0] = c;
            g.update_negative_weight_observables(ob);
            g.update_negative_weight_detection_events(u);
            g.update_negative_weight_detection_events(v);
            g.negative_weight_sum += wi;
            s.negative_weight_edges.push_back({u, v});
            mk = pm::WEIGHT_SIGN;
        }
        pm::weight_int a = std::abs(wi);
        g.nodes[u].neighbor_weights[su] = a;
        g.nodes[v].neighbor_weights[sv] = a;
        s.nodes[u].neighbor_weights[su] = a;
        s.nodes[v].neighbor_weights[sv] = a;
        s.nodes[u].neighbor_markers[su] = mk;
        s.nodes[v].neighbor_markers[sv] = mk;
        s.nodes[u].neighbor_observable_indices[su][0] = c;
        s.nodes[v].neighbor_observable_indices[sv][0] = c;
    }
    for (int64_t k : P.bnd) {                          // add_boundary_edge, node order
        size_t u = (size_t)P.e_u[k];
        size_t c = (size_t)P.e_c[k];
        pm::signed_weight_int wi = discretise(P.e_w[k], nc);
        uint8_t mk = 0;
        if (wi < 0) {
            ob[0] = c;
            g.update_negative_weight_observables(ob);
            g.update_negative_weight_detection_events(u);
            g.negative_weight_sum += wi;
            s.negative_weight_edges.push_back({u, SIZE_MAX});
            mk = pm::WEIGHT_SIGN;
        }
        pm::weight_int a = std::abs(wi);
        g.nodes[u].neighbor_weights[0] = a;
        s.nodes[u].neighbor_weights[0] = a;
        s.nodes[u].neighbor_markers[0] = mk;
        s.nodes[u].neighbor_observable_indices[0][0] = c;
    }
    g.normalising_constant = nc * 2;
    P.mwpm.flooder.sync_negative_weight_observables_and_detection_events();
}

void set_err(char *err, int64_t errlen, const std::string &m) {
    if (err && errlen > 0) {
        std::strncpy(err, m.c_str(), (size_t)errlen - 1);
        err[errlen - 1] = 0;
    }
}

}  // namespace

extern "C" {

// Builds the graphs of check matrix H (CSC: indptr[ncols + 1], indices) with initial weights w0.
// Returns a handle, or nullptr with a message in err.
void *pmp_new(int64_t nrows, int64_t ncols, const int64_t *indptr, const int64_t *indices, const double *w0,
              char *err, int64_t errlen) {
    Pmp *P = new Pmp();
    try {
        P->nrows = (size_t)nrows;
        P->ncols = (size_t)ncols;
        if (ncols <= (int64_t)(sizeof(pm::obs_int) * 8))   // PyMatching decodes <= 64 observables another way
            throw std::invalid_argument("pmp needs more than 64 columns");
        std::unordered_map<uint64_t, int64_t> group;       // node pair -> edge index
        std::vector<std::vector<int64_t>> cols;
        bool has_boundary = false;
        for (int64_t c = 0; c < ncols; c++) {
            int64_t a = indptr[c], b = indptr[c + 1], nd = b - a;
            if (nd == 0)
                continue;
            if (nd > 2)
                throw std::invalid_argument("column with more than two ones");
            int64_t u = indices[a];
            int64_t v = nd == 2 ? indices[a + 1] : nrows;
            if (u < 0 || u >= nrows || v < 0 || v > nrows || (nd == 2 && v == nrows))
                throw std::invalid_argument("row index out of range");
            if (u == v)
                throw std::invalid_argument("self-loop (not supported by pmp)");
            uint64_t key = (uint64_t)std::min(u, v) * (uint64_t)(nrows + 1) + (uint64_t)std::max(u, v);
            auto it = group.find(key);
            if (it == group.end()) {
                group.emplace(key, (int64_t)P->e_u.size());
                P->e_bnd.push_back(nd == 1);
                P->e_u.push_back(u);
                P->e_v.push_back(v);
                cols.push_back({c});
                has_boundary = has_boundary || nd == 1;
            } else {
                cols[(size_t)it->second].push_back(c);
            }
        }
        size_t ne = P->e_u.size();
        for (size_t k = 0; k < ne; k++) {
            P->e_mb.push_back((int64_t)P->mem.size());
            P->mem.insert(P->mem.end(), cols[k].begin(), cols[k].end());
            P->e_me.push_back((int64_t)P->mem.size());
        }
        std::vector<int64_t> bnd_of_node((size_t)nrows, -1);
        for (size_t k = 0; k < ne; k++) {
            if (P->e_bnd[k])
                bnd_of_node[(size_t)P->e_u[k]] = (int64_t)k;
            else
                P->reg.push_back((int64_t)k);
        }
        for (int64_t u = 0; u < nrows; u++)
            if (bnd_of_node[(size_t)u] >= 0)
                P->bnd.push_back(bnd_of_node[(size_t)u]);
        P->nnodes = P->nrows + (has_boundary ? 1 : 0);
        P->e_w.assign(ne, 0.0);
        P->e_c.assign(ne, 0);
        // to_matching_graph / to_search_graph with the initial weights
        merge_columns(*P, w0);
        double nc = normalising_constant(*P);
        pm::MatchingGraph mg(P->nnodes, P->ncols);
        pm::SearchGraph sg(P->nnodes);
        for (int64_t k : P->reg) {
            pm::signed_weight_int wi = discretise(P->e_w[k], nc);
            std::vector<size_t> ob = {(size_t)P->e_c[k]};
            mg.add_edge((size_t)P->e_u[k], (size_t)P->e_v[k], wi, ob, {});
            sg.add_edge((size_t)P->e_u[k], (size_t)P->e_v[k], wi, ob, {});
        }
        for (int64_t k : P->bnd) {
            pm::signed_weight_int wi = discretise(P->e_w[k], nc);
            std::vector<size_t> ob = {(size_t)P->e_c[k]};
            mg.add_boundary_edge((size_t)P->e_u[k], wi, ob, {});
            sg.add_boundary_edge((size_t)P->e_u[k], wi, ob, {});
        }
        mg.normalising_constant = nc * 2;
        if (has_boundary) {
            mg.is_user_graph_boundary_node.clear();
            mg.is_user_graph_boundary_node.resize(P->nnodes, false);
            mg.is_user_graph_boundary_node[P->nrows] = true;
        }
        mg.convert_implied_weights(nc * 2);
        sg.convert_implied_weights(nc * 2);
        // The unconverted implied-weight tables are read only by add_edge / convert_implied_weights (the graphs' move
        // constructors copy them); free them before the move.
        mg.edges_to_implied_weights_unconverted.clear();
        sg.edges_to_implied_weights_unconverted.clear();
        P->mwpm = pm::Mwpm(pm::GraphFlooder(std::move(mg)), pm::SearchFlooder(std::move(sg)));
        P->mwpm.flooder.sync_negative_weight_observables_and_detection_events();
        P->mwpm.flooder.graph.loaded_from_dem_without_correlations = false;
        // neighbour slots, identical in the matching and the search graph
        auto &g = P->mwpm.flooder.graph;
        auto &s = P->mwpm.search_flooder.graph;
        P->e_su.assign(ne, 0);
        P->e_sv.assign(ne, 0);
        for (int64_t k : P->reg) {
            size_t u = (size_t)P->e_u[k], v = (size_t)P->e_v[k];
            size_t su = g.nodes[u].index_of_neighbor(&g.nodes[v]);
            size_t sv = g.nodes[v].index_of_neighbor(&g.nodes[u]);
            if (su == SIZE_MAX || sv == SIZE_MAX || s.nodes[u].index_of_neighbor(&s.nodes[v]) != su ||
                s.nodes[v].index_of_neighbor(&s.nodes[u]) != sv || s.nodes[u].neighbor_observable_indices[su].size() != 1 ||
                s.nodes[v].neighbor_observable_indices[sv].size() != 1)
                throw std::runtime_error("neighbour slots differ between the matching and the search graph");
            P->e_su[(size_t)k] = (uint32_t)su;
            P->e_sv[(size_t)k] = (uint32_t)sv;
        }
        for (int64_t k : P->bnd) {
            size_t u = (size_t)P->e_u[k];
            if (g.nodes[u].neighbors.empty() || g.nodes[u].neighbors[0] != nullptr || s.nodes[u].neighbors.empty() ||
                s.nodes[u].neighbors[0] != nullptr || s.nodes[u].neighbor_observable_indices[0].size() != 1)
                throw std::runtime_error("boundary slot is not slot 0");
        }
        P->obs.assign(P->ncols, 0);
        return P;
    } catch (const std::exception &e) {
        set_err(err, errlen, e.what());
        delete P;
        return nullptr;
    }
}

// Decodes syndrome syn[synlen] (one byte per detector, as Matching.decode's 1-d syndrome) with weights w[ncols].
// Writes the correction (one byte per column) to out[ncols].  Returns 0, or -1 with a message in err.
int64_t pmp_decode(void *h, const double *w, const uint8_t *syn, int64_t synlen, uint8_t *out, char *err,
                   int64_t errlen) {
    Pmp &P = *(Pmp *)h;
    try {
        if ((size_t)synlen < P.nrows || (size_t)synlen > P.nnodes)
            throw std::invalid_argument("syndrome length");
        set_weights(P, w);
        P.det.clear();
        for (int64_t i = 0; i < synlen; i++)
            if (syn[i])
                P.det.push_back((uint64_t)i);
        P.mwpm.reset();
        std::fill(P.obs.begin(), P.obs.end(), 0);
        pm::total_weight_int weight = 0;
        decode_many_observables(P.mwpm, P.det, P.obs.data(), weight);
        std::memcpy(out, P.obs.data(), P.ncols);
        return 0;
    } catch (const std::exception &e) {
        set_err(err, errlen, e.what());
        return -1;
    }
}

void pmp_free(void *h) {
    delete (Pmp *)h;
}

int64_t pmp_num_edges(void *h) {
    Pmp &P = *(Pmp *)h;
    return (int64_t)P.e_u.size();
}

}  // extern "C"
