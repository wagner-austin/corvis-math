// Fast C++20 bitmask graph6 property checker for nauty-geng / nauty-planarg pipelines.
// Reads graph6 lines from stdin (untrusted producer stream) and emits one strict JSON object
// on stdout reporting checked graph count and first witness (if any).
// Compile: g++ -O3 -std=c++20 -Wall -Wextra -Werror -o graph6_checker graph6_checker.cpp

#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

struct BitGraph {
    int n = 0;
    int edges = 0;
    uint64_t adj[64] = {};
};

bool decode_graph6(const std::string& line, BitGraph& g) {
    if (line.empty()) return false;
    std::size_t pos = 0;
    int n = 0;
    unsigned char first = static_cast<unsigned char>(line[0]);
    if (first < 63 || first > 126) return false;
    if (first < 126) {
        n = static_cast<int>(first) - 63;
        pos = 1;
    } else {
        // 3-byte extended length (63 <= n <= 258047); we only support n <= 64 bitmask graphs.
        if (line.size() < 4) return false;
        n = ((static_cast<int>(static_cast<unsigned char>(line[1]) - 63)) << 12) |
            ((static_cast<int>(static_cast<unsigned char>(line[2]) - 63)) << 6) |
            (static_cast<int>(static_cast<unsigned char>(line[3]) - 63));
        pos = 4;
    }
    if (n < 1 || n > 64) return false;
    g.n = n;
    g.edges = 0;
    for (int i = 0; i < n; ++i) g.adj[i] = 0ULL;

    int bit_pos = 0;
    int cur_byte = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_pos == 0) {
                if (pos >= line.size()) return false;
                unsigned char ch = static_cast<unsigned char>(line[pos++]);
                if (ch < 63 || ch > 126) return false;
                cur_byte = static_cast<int>(ch) - 63;
                bit_pos = 6;
            }
            --bit_pos;
            if ((cur_byte >> bit_pos) & 1) {
                g.adj[i] |= (1ULL << j);
                g.adj[j] |= (1ULL << i);
                ++g.edges;
            }
        }
    }
    return true;
}

bool has_clique_rec(const uint64_t* adj, uint64_t candidates, int need) {
    if (need <= 0) return true;
    if (std::popcount(candidates) < need) return false;
    if (need == 1) return candidates != 0ULL;
    while (candidates != 0ULL) {
        if (std::popcount(candidates) < need) return false;
        int v = std::countr_zero(candidates);
        candidates &= ~(1ULL << v);
        if (has_clique_rec(adj, candidates & adj[v], need - 1)) return true;
    }
    return false;
}

bool has_clique(const BitGraph& g, int k) {
    if (k <= 0) return true;
    if (k > g.n) return false;
    uint64_t all_mask = (g.n == 64) ? ~0ULL : ((1ULL << g.n) - 1ULL);
    return has_clique_rec(g.adj, all_mask, k);
}

bool has_indep_set(const BitGraph& g, int k) {
    if (k <= 0) return true;
    if (k > g.n) return false;
    uint64_t all_mask = (g.n == 64) ? ~0ULL : ((1ULL << g.n) - 1ULL);
    uint64_t comp[64] = {};
    for (int i = 0; i < g.n; ++i) {
        comp[i] = (all_mask ^ g.adj[i]) & ~(1ULL << i);
    }
    return has_clique_rec(comp, all_mask, k);
}

bool has_c4(const BitGraph& g) {
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (std::popcount(g.adj[u] & g.adj[v]) >= 2) return true;
        }
    }
    return false;
}

bool has_k23(const BitGraph& g) {
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (std::popcount(g.adj[u] & g.adj[v]) >= 3) return true;
        }
    }
    return false;
}

int shortest_cycle(const BitGraph& g) {
    int best = g.n + 1;
    int dist[64];
    int parent[64];
    int queue[64];
    for (int s = 0; s < g.n; ++s) {
        for (int i = 0; i < g.n; ++i) {
            dist[i] = -1;
            parent[i] = -1;
        }
        int head = 0;
        int tail = 0;
        dist[s] = 0;
        queue[tail++] = s;
        while (head < tail) {
            int u = queue[head++];
            if (dist[u] * 2 + 1 >= best) break;
            uint64_t nbrs = g.adj[u];
            while (nbrs != 0ULL) {
                int v = std::countr_zero(nbrs);
                nbrs &= ~(1ULL << v);
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    queue[tail++] = v;
                } else if (parent[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
    }
    return (best > g.n) ? 0 : best;
}

bool is_k_colorable_rec(const BitGraph& g, int v, int k, int* color, uint64_t* used_by_color) {
    if (v == g.n) return true;
    uint64_t nbrs = g.adj[v];
    for (int c = 0; c < k; ++c) {
        if ((used_by_color[c] & nbrs) == 0ULL) {
            color[v] = c;
            used_by_color[c] |= (1ULL << v);
            if (is_k_colorable_rec(g, v + 1, k, color, used_by_color)) return true;
            used_by_color[c] &= ~(1ULL << v);
        }
    }
    color[v] = -1;
    return false;
}

bool is_k_colorable(const BitGraph& g, int k) {
    if (k <= 0) return g.n == 0;
    if (k >= g.n) return true;
    int color[64];
    uint64_t used[64] = {};
    for (int i = 0; i < g.n; ++i) color[i] = -1;
    return is_k_colorable_rec(g, 0, k, color, used);
}

int path_number_lower_bound(int n, const uint64_t* adj) {
    int odd_verts = 0;
    int max_deg = 0;
    int comp_lb = 0;
    uint64_t visited = 0ULL;
    for (int v = 0; v < n; ++v) {
        int d = std::popcount(adj[v]);
        if (d == 0) continue;
        if (d > max_deg) max_deg = d;
        if (d & 1) ++odd_verts;
        if ((visited & (1ULL << v)) == 0ULL) {
            uint64_t frontier = 1ULL << v;
            visited |= frontier;
            bool has_odd = false;
            while (frontier != 0ULL) {
                int u = std::countr_zero(frontier);
                frontier &= ~(1ULL << u);
                if (std::popcount(adj[u]) & 1) has_odd = true;
                uint64_t nexts = adj[u] & ~visited;
                visited |= nexts;
                frontier |= nexts;
            }
            comp_lb += has_odd ? 1 : 2;
        }
    }
    int lb = (max_deg + 1) / 2;
    if (odd_verts / 2 > lb) lb = odd_verts / 2;
    if (comp_lb > lb) lb = comp_lb;
    return lb;
}

bool greedy_path_decompose(int n, const uint64_t* adj_in, int max_paths) {
    uint64_t rem[64];
    int rem_edges = 0;
    for (int i = 0; i < n; ++i) {
        rem[i] = adj_in[i];
        rem_edges += std::popcount(rem[i]);
    }
    rem_edges /= 2;
    int used_paths = 0;
    while (rem_edges > 0) {
        if (used_paths >= max_paths) return false;
        int cur = -1;
        int best_odd_deg = 1000;
        int best_even_deg = 1000;
        int best_even = -1;
        for (int v = 0; v < n; ++v) {
            int d = std::popcount(rem[v]);
            if (d == 0) continue;
            if ((d & 1) && d < best_odd_deg) {
                best_odd_deg = d;
                cur = v;
            } else if (!(d & 1) && d < best_even_deg) {
                best_even_deg = d;
                best_even = v;
            }
        }
        if (cur < 0) cur = best_even;
        uint64_t used_v = 1ULL << cur;
        while (true) {
            uint64_t cands = rem[cur] & ~used_v;
            if (cands == 0ULL) break;
            int best_nxt = -1;
            int best_deg = -1;
            while (cands != 0ULL) {
                int w = std::countr_zero(cands);
                cands &= ~(1ULL << w);
                int dw = std::popcount(rem[w]);
                if (dw > best_deg) {
                    best_deg = dw;
                    best_nxt = w;
                }
            }
            rem[cur] &= ~(1ULL << best_nxt);
            rem[best_nxt] &= ~(1ULL << cur);
            --rem_edges;
            used_v |= (1ULL << best_nxt);
            cur = best_nxt;
        }
        ++used_paths;
    }
    return true;
}

bool can_path_decompose_bt(int n, uint64_t* rem, int rem_edges, int budget);

bool extend_left_and_recurse(int n, uint64_t* rem, int rem_edges, int budget,
                             int cur_l, uint64_t visited) {
    // Try extending left end first (longer paths first) before stopping.
    uint64_t cands = rem[cur_l] & ~visited;
    while (cands != 0ULL) {
        int nxt = std::countr_zero(cands);
        cands &= ~(1ULL << nxt);
        rem[cur_l] &= ~(1ULL << nxt);
        rem[nxt] &= ~(1ULL << cur_l);
        if (extend_left_and_recurse(n, rem, rem_edges - 1, budget, nxt,
                                    visited | (1ULL << nxt))) {
            rem[cur_l] |= (1ULL << nxt);
            rem[nxt] |= (1ULL << cur_l);
            return true;
        }
        rem[cur_l] |= (1ULL << nxt);
        rem[nxt] |= (1ULL << cur_l);
    }
    return can_path_decompose_bt(n, rem, rem_edges, budget - 1);
}

bool extend_right_and_branch(int n, uint64_t* rem, int rem_edges, int budget,
                             int u0, int cur_r, uint64_t visited) {
    uint64_t cands = rem[cur_r] & ~visited;
    while (cands != 0ULL) {
        int nxt = std::countr_zero(cands);
        cands &= ~(1ULL << nxt);
        rem[cur_r] &= ~(1ULL << nxt);
        rem[nxt] &= ~(1ULL << cur_r);
        if (extend_right_and_branch(n, rem, rem_edges - 1, budget, u0, nxt,
                                    visited | (1ULL << nxt))) {
            rem[cur_r] |= (1ULL << nxt);
            rem[nxt] |= (1ULL << cur_r);
            return true;
        }
        rem[cur_r] |= (1ULL << nxt);
        rem[nxt] |= (1ULL << cur_r);
    }
    return extend_left_and_recurse(n, rem, rem_edges, budget, u0, visited);
}

bool can_path_decompose_bt(int n, uint64_t* rem, int rem_edges, int budget) {
    if (rem_edges <= budget) return true;
    if (path_number_lower_bound(n, rem) > budget) return false;
    int u0 = -1;
    for (int u = 0; u < n; ++u) {
        if (rem[u] != 0ULL) {
            u0 = u;
            break;
        }
    }
    int v0 = std::countr_zero(rem[u0]);
    rem[u0] &= ~(1ULL << v0);
    rem[v0] &= ~(1ULL << u0);
    uint64_t visited = (1ULL << u0) | (1ULL << v0);
    bool ok = extend_right_and_branch(n, rem, rem_edges - 1, budget, u0, v0, visited);
    rem[u0] |= (1ULL << v0);
    rem[v0] |= (1ULL << u0);
    return ok;
}

bool can_path_decompose(const BitGraph& g, int max_paths) {
    if (g.edges <= max_paths) return true;
    if (path_number_lower_bound(g.n, g.adj) > max_paths) return false;
    if (greedy_path_decompose(g.n, g.adj, max_paths)) return true;
    uint64_t rem[64];
    for (int i = 0; i < g.n; ++i) rem[i] = g.adj[i];
    return can_path_decompose_bt(g.n, rem, g.edges, max_paths);
}

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char ch : s) {
        if (ch == '\\') out += "\\\\";
        else if (ch == '"') out += "\\\"";
        else out += ch;
    }
    return out;
}

void emit_json(const std::string& mode, std::uint64_t checked, bool found,
               const std::string& witness_g6, const BitGraph& g) {
    std::cout << "{\"mode\":\"" << json_escape(mode)
              << "\",\"checked_graphs\":" << checked
              << ",\"found\":" << (found ? "true" : "false")
              << ",\"witness_graph6\":";
    if (!found) {
        std::cout << "null,\"n\":0,\"edges\":0,\"adjacency_edges\":[]}\n";
        return;
    }
    std::cout << "\"" << json_escape(witness_g6) << "\",\"n\":" << g.n
              << ",\"edges\":" << g.edges << ",\"adjacency_edges\":[";
    bool first = true;
    for (int u = 0; u < g.n; ++u) {
        uint64_t m = g.adj[u] >> (u + 1);
        int v = u + 1;
        while (m != 0ULL) {
            int shift = std::countr_zero(m);
            v += shift;
            if (!first) std::cout << ",";
            first = false;
            std::cout << "[" << u << "," << v << "]";
            m >>= (shift + 1);
            ++v;
        }
    }
    std::cout << "]}\n";
}

}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    if (argc < 4) {
        std::cerr << "usage: graph6_checker <mode> <arg1> <arg2> [max_graphs]\n";
        return 2;
    }
    std::string mode = argv[1];
    std::string arg1 = argv[2];
    std::string arg2 = argv[3];
    std::uint64_t max_graphs = 0;
    if (argc >= 5) {
        max_graphs = std::strtoull(argv[4], nullptr, 10);
    }

    int p1 = 0;
    int p2 = 0;
    if (mode == "ramsey_avoid" || mode == "chromatic_girth") {
        p1 = std::atoi(arg1.c_str());
        p2 = std::atoi(arg2.c_str());
        if (p1 < 2 || p2 < 2) {
            std::cerr << "invalid integer parameters for mode " << mode << "\n";
            return 2;
        }
    } else if (mode == "extremal_forbid") {
        p2 = std::atoi(arg2.c_str());
        if (arg1 != "C3" && arg1 != "C4" && arg1 != "K4" && arg1 != "C3_C4" && arg1 != "K23") {
            std::cerr << "unknown forbidden subgraph: " << arg1 << "\n";
            return 2;
        }
        if (p2 < 0) {
            std::cerr << "invalid min_edges\n";
            return 2;
        }
    } else if (mode == "path_decomposition_gt") {
        p1 = std::atoi(arg1.c_str());
        if (p1 < 1) {
            std::cerr << "invalid max_paths for path_decomposition_gt\n";
            return 2;
        }
    } else {
        std::cerr << "unknown mode: " << mode << "\n";
        return 2;
    }

    std::uint64_t checked = 0;
    std::string line;
    BitGraph g;
    while (std::getline(std::cin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty()) continue;
        if (!decode_graph6(line, g)) {
            std::cerr << "invalid graph6 line at index " << checked << "\n";
            return 3;
        }
        ++checked;
        bool match = false;
        if (mode == "ramsey_avoid") {
            match = !has_clique(g, p1) && !has_indep_set(g, p2);
        } else if (mode == "extremal_forbid") {
            if (g.edges >= p2) {
                if (arg1 == "C3") match = !has_clique(g, 3);
                else if (arg1 == "C4") match = !has_c4(g);
                else if (arg1 == "K4") match = !has_clique(g, 4);
                else if (arg1 == "C3_C4") match = !has_clique(g, 3) && !has_c4(g);
                else if (arg1 == "K23") match = !has_k23(g);
            }
        } else if (mode == "chromatic_girth") {
            int girth = shortest_cycle(g);
            bool girth_ok = (girth == 0 || girth >= p1);
            if (girth_ok) {
                match = !is_k_colorable(g, p2 - 1);
            }
        } else if (mode == "path_decomposition_gt") {
            match = !can_path_decompose(g, p1);
        }
        if (match) {
            emit_json(mode, checked, true, line, g);
            return 0;
        }
        if (max_graphs > 0 && checked >= max_graphs) {
            break;
        }
    }
    emit_json(mode, checked, false, "", g);
    return 0;
}
