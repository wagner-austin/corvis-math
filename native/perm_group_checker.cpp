// Fast C++20 native permutation-group verifier for pinned GAP receipts.
// Performs exact BFS group closure, exact derived-series solvability checks, and
// exact domain-wide homomorphism relation verification under GAP right-action
// convention: (a * b)(i) = b[a[i] - 1].
// Compile: g++ -O3 -std=c++20 -Wall -Wextra -Werror -o perm_group_checker perm_group_checker.cpp

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using Perm = std::vector<uint16_t>;

struct PermHash {
    std::size_t operator()(const Perm& p) const noexcept {
        std::size_t h = 1469598103934665603ULL;
        for (uint16_t v : p) {
            h ^= static_cast<std::size_t>(v);
            h *= 1099511628211ULL;
        }
        return h;
    }
};

Perm perm_identity(int deg) {
    Perm id(static_cast<std::size_t>(deg));
    for (int i = 0; i < deg; ++i) id[static_cast<std::size_t>(i)] = static_cast<uint16_t>(i + 1);
    return id;
}

bool is_valid_perm(const Perm& p, int deg) {
    if (static_cast<int>(p.size()) != deg) return false;
    std::vector<uint8_t> seen(static_cast<std::size_t>(deg), 0);
    for (uint16_t v : p) {
        if (v < 1 || static_cast<int>(v) > deg) return false;
        if (seen[static_cast<std::size_t>(v - 1)]) return false;
        seen[static_cast<std::size_t>(v - 1)] = 1;
    }
    return true;
}

Perm perm_compose(const Perm& a, const Perm& b) {
    const std::size_t n = a.size();
    Perm out(n);
    for (std::size_t i = 0; i < n; ++i) {
        out[i] = b[static_cast<std::size_t>(a[i] - 1)];
    }
    return out;
}

Perm perm_inverse(const Perm& p) {
    const std::size_t n = p.size();
    Perm inv(n);
    for (std::size_t i = 0; i < n; ++i) {
        inv[static_cast<std::size_t>(p[i] - 1)] = static_cast<uint16_t>(i + 1);
    }
    return inv;
}

uint64_t perm_order(const Perm& p) {
    const std::size_t n = p.size();
    std::vector<uint8_t> seen(n, 0);
    uint64_t ord = 1;
    for (std::size_t start = 0; start < n; ++start) {
        if (seen[start]) continue;
        std::size_t cur = start;
        uint64_t cyc = 0;
        while (!seen[cur]) {
            seen[cur] = 1;
            cur = static_cast<std::size_t>(p[cur] - 1);
            ++cyc;
        }
        ord = std::lcm(ord, cyc);
    }
    return ord;
}

bool read_perm(std::istream& in, int deg, Perm& out) {
    out.resize(static_cast<std::size_t>(deg));
    for (int i = 0; i < deg; ++i) {
        int val = 0;
        if (!(in >> val) || val < 1 || val > deg) return false;
        out[static_cast<std::size_t>(i)] = static_cast<uint16_t>(val);
    }
    return is_valid_perm(out, deg);
}

bool bounded_closure(
    const std::vector<Perm>& gens,
    int deg,
    std::size_t max_order,
    std::vector<Perm>& out_elems
) {
    Perm ident = perm_identity(deg);
    std::unordered_set<Perm, PermHash> seen;
    seen.reserve(std::min<std::size_t>(max_order, 4096) + 16);
    seen.insert(ident);
    out_elems.clear();
    out_elems.push_back(ident);

    std::vector<Perm> steps;
    steps.reserve(gens.size() * 2);
    for (const auto& g : gens) steps.push_back(g);
    for (const auto& g : gens) steps.push_back(perm_inverse(g));

    std::size_t q_idx = 0;
    while (q_idx < out_elems.size()) {
        Perm cur = out_elems[q_idx++];
        for (const auto& step : steps) {
            Perm nxt = perm_compose(cur, step);
            if (seen.insert(nxt).second) {
                if (seen.size() > max_order) return false;
                out_elems.push_back(std::move(nxt));
            }
        }
    }
    return true;
}

bool check_solvable_derived(const std::vector<Perm>& group_elems, int deg) {
    Perm ident = perm_identity(deg);
    std::vector<Perm> cur = group_elems;
    while (cur.size() > 1) {
        std::vector<Perm> invs;
        invs.reserve(cur.size());
        for (const auto& g : cur) invs.push_back(perm_inverse(g));

        std::unordered_set<Perm, PermHash> comm_set;
        std::vector<Perm> comm_gens;
        for (std::size_t i = 0; i < cur.size(); ++i) {
            for (std::size_t j = i + 1; j < cur.size(); ++j) {
                Perm c = perm_compose(perm_compose(perm_compose(invs[i], invs[j]), cur[i]), cur[j]);
                if (c != ident && comm_set.insert(c).second) {
                    comm_gens.push_back(std::move(c));
                }
            }
        }
        if (comm_gens.empty()) return true;
        std::vector<Perm> derived;
        if (!bounded_closure(comm_gens, deg, cur.size(), derived)) return false;
        if (derived.size() == cur.size()) return false;
        cur = std::move(derived);
    }
    return true;
}

int run_closure_mode(std::istream& in) {
    int deg = 0;
    std::size_t max_order = 0;
    int check_solv = 0;
    uint64_t target_ord = 0;
    int check_ctr = 0;
    int num_gens = 0;
    if (!(in >> deg >> max_order >> check_solv >> target_ord >> check_ctr >> num_gens)) {
        std::cout << "{\"ok\":false,\"error\":\"invalid_header\"}\n";
        return 0;
    }
    if (deg < 2 || deg > 256 || num_gens < 1 || max_order < 1) {
        std::cout << "{\"ok\":false,\"error\":\"invalid_bounds\"}\n";
        return 0;
    }
    std::vector<Perm> gens(static_cast<std::size_t>(num_gens));
    for (int i = 0; i < num_gens; ++i) {
        if (!read_perm(in, deg, gens[static_cast<std::size_t>(i)])) {
            std::cout << "{\"ok\":false,\"error\":\"invalid_generator\"}\n";
            return 0;
        }
    }

    bool abelian = true;
    for (int i = 0; i < num_gens && abelian; ++i) {
        for (int j = i + 1; j < num_gens; ++j) {
            if (perm_compose(gens[static_cast<std::size_t>(i)], gens[static_cast<std::size_t>(j)]) !=
                perm_compose(gens[static_cast<std::size_t>(j)], gens[static_cast<std::size_t>(i)])) {
                abelian = false;
                break;
            }
        }
    }

    std::vector<Perm> elems;
    if (!bounded_closure(gens, deg, max_order, elems)) {
        std::cout << "{\"ok\":true,\"exceeded\":true,\"order\":0,\"abelian\":"
                  << (abelian ? "true" : "false")
                  << ",\"solvable\":null,\"has_target_order\":false,\"has_nontrivial_center\":false}\n";
        return 0;
    }

    bool has_target = false;
    if (target_ord >= 2) {
        for (const auto& e : elems) {
            if (perm_order(e) == target_ord) {
                has_target = true;
                break;
            }
        }
    }

    bool has_center = false;
    if (check_ctr != 0) {
        Perm ident = perm_identity(deg);
        for (const auto& e : elems) {
            if (e == ident) continue;
            bool central = true;
            for (const auto& s : gens) {
                if (perm_compose(e, s) != perm_compose(s, e)) {
                    central = false;
                    break;
                }
            }
            if (central) {
                has_center = true;
                break;
            }
        }
    }

    std::string solv_json = "null";
    if (check_solv != 0) {
        solv_json = check_solvable_derived(elems, deg) ? "true" : "false";
    }

    std::cout << "{\"ok\":true,\"exceeded\":false,\"order\":" << elems.size()
              << ",\"abelian\":" << (abelian ? "true" : "false")
              << ",\"solvable\":" << solv_json
              << ",\"has_target_order\":" << (has_target ? "true" : "false")
              << ",\"has_nontrivial_center\":" << (has_center ? "true" : "false") << "}\n";
    return 0;
}

int run_hom_mode(std::istream& in) {
    int dom_deg = 0;
    int cod_deg = 0;
    std::size_t max_order = 0;
    int num_dom = 0;
    int num_cod = 0;
    if (!(in >> dom_deg >> cod_deg >> max_order >> num_dom >> num_cod)) {
        std::cout << "{\"ok\":false,\"error\":\"invalid_header\"}\n";
        return 0;
    }
    if (dom_deg < 2 || dom_deg > 256 || cod_deg < 2 || cod_deg > 256 || num_dom < 1 || num_cod < 1) {
        std::cout << "{\"ok\":false,\"error\":\"invalid_bounds\"}\n";
        return 0;
    }
    std::vector<Perm> dom_gens(static_cast<std::size_t>(num_dom));
    std::vector<Perm> img_gens(static_cast<std::size_t>(num_dom));
    std::vector<Perm> cod_gens(static_cast<std::size_t>(num_cod));
    for (int i = 0; i < num_dom; ++i) {
        if (!read_perm(in, dom_deg, dom_gens[static_cast<std::size_t>(i)])) {
            std::cout << "{\"ok\":false,\"error\":\"invalid_dom_gen\"}\n";
            return 0;
        }
    }
    for (int i = 0; i < num_dom; ++i) {
        if (!read_perm(in, cod_deg, img_gens[static_cast<std::size_t>(i)])) {
            std::cout << "{\"ok\":false,\"error\":\"invalid_img_gen\"}\n";
            return 0;
        }
    }
    for (int i = 0; i < num_cod; ++i) {
        if (!read_perm(in, cod_deg, cod_gens[static_cast<std::size_t>(i)])) {
            std::cout << "{\"ok\":false,\"error\":\"invalid_cod_gen\"}\n";
            return 0;
        }
    }

    std::vector<std::pair<Perm, Perm>> steps;
    steps.reserve(static_cast<std::size_t>(num_dom) * 2);
    for (int i = 0; i < num_dom; ++i) {
        steps.emplace_back(dom_gens[static_cast<std::size_t>(i)], img_gens[static_cast<std::size_t>(i)]);
    }
    for (int i = 0; i < num_dom; ++i) {
        steps.emplace_back(
            perm_inverse(dom_gens[static_cast<std::size_t>(i)]),
            perm_inverse(img_gens[static_cast<std::size_t>(i)])
        );
    }

    Perm dom_id = perm_identity(dom_deg);
    Perm cod_id = perm_identity(cod_deg);
    std::unordered_map<Perm, Perm, PermHash> phi;
    phi.reserve(std::min<std::size_t>(max_order, 1024) + 16);
    phi.emplace(dom_id, cod_id);

    std::queue<Perm> q;
    q.push(dom_id);
    while (!q.empty()) {
        Perm cur = std::move(q.front());
        q.pop();
        Perm cur_img = phi.at(cur);
        for (const auto& [s_dom, s_cod] : steps) {
            Perm nxt = perm_compose(cur, s_dom);
            Perm nxt_img = perm_compose(cur_img, s_cod);
            auto it = phi.find(nxt);
            if (it != phi.end()) {
                if (it->second != nxt_img) {
                    std::cout << "{\"ok\":true,\"exceeded\":false,\"valid_hom\":false,"
                                 "\"domain_order\":0,\"image_order\":0,\"surjective\":false}\n";
                    return 0;
                }
            } else {
                if (phi.size() >= max_order) {
                    std::cout << "{\"ok\":true,\"exceeded\":true,\"valid_hom\":false,"
                                 "\"domain_order\":0,\"image_order\":0,\"surjective\":false}\n";
                    return 0;
                }
                phi.emplace(nxt, std::move(nxt_img));
                q.push(std::move(nxt));
            }
        }
    }

    std::unordered_set<Perm, PermHash> image_set;
    image_set.reserve(phi.size());
    for (const auto& kv : phi) image_set.insert(kv.second);

    bool surjective = true;
    for (const auto& cg : cod_gens) {
        if (image_set.find(cg) == image_set.end()) {
            surjective = false;
            break;
        }
    }
    std::cout << "{\"ok\":true,\"exceeded\":false,\"valid_hom\":true,\"domain_order\":"
              << phi.size() << ",\"image_order\":" << image_set.size()
              << ",\"surjective\":" << (surjective ? "true" : "false") << "}\n";
    return 0;
}

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string mode;
    if (!(std::cin >> mode)) {
        std::cout << "{\"ok\":false,\"error\":\"missing_mode\"}\n";
        return 0;
    }
    if (mode == "closure") return run_closure_mode(std::cin);
    if (mode == "hom") return run_hom_mode(std::cin);
    std::cout << "{\"ok\":false,\"error\":\"unknown_mode\"}\n";
    return 0;
}
