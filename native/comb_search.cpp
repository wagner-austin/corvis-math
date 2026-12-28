// Clean-room C++20 (-O3) combinatorial search kernel for erdos-pilot.
// Acts strictly as an UNTRUSTED PRODUCER: outputs JSON witnesses that must be
// independently verified in a fresh verifier process before acceptance.
//
// Modes:
//   monotone_ap_perm <n> <k> [max_nodes]
//   magma_search <n> <law_mode> [max_nodes]
//   magma_ast <n> <lhs_eq> <rhs_eq> [max_nodes]
//     where <lhs_eq>/<rhs_eq> are magma identities over {x,y,z,w} with binary '*' and '='.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

bool has_monotone_ap(const std::vector<int>& seq, int k) {
  const int m = static_cast<int>(seq.size());
  if (m < k) return false;
  const int last = seq[m - 1];
  for (int i = m - 2; i >= 0; --i) {
    const int prev = seq[i];
    const int d = last - prev;
    if (d == 0) continue;
    int need = prev - d;
    int found = 2;
    for (int j = i - 1; j >= 0 && found < k; --j) {
      if (seq[j] == need) {
        ++found;
        need -= d;
      }
    }
    if (found == k) return true;
  }
  return false;
}

bool search_ap_free_perm(int n, int k, std::vector<int>& cur, std::vector<bool>& used,
                         uint64_t& nodes, uint64_t max_nodes) {
  const int pos = static_cast<int>(cur.size());
  if (pos == n) return true;
  if (++nodes > max_nodes) return false;
  for (int v = 0; v < n; ++v) {
    if (used[v]) continue;
    if (pos == 0 && n >= 2 && v > (n - 1) / 2) break;
    used[v] = true;
    cur.push_back(v);
    if (!has_monotone_ap(cur, k)) {
      if (search_ap_free_perm(n, k, cur, used, nodes, max_nodes)) return true;
    }
    cur.pop_back();
    used[v] = false;
  }
  return false;
}

// Magma term AST for general equational identities over variables x(0), y(1), z(2), w(3).
struct Term {
  int var_idx = -1;  // 0=x, 1=y, 2=z, 3=w, -1=op
  std::unique_ptr<Term> left;
  std::unique_ptr<Term> right;

  int eval(int n, const std::vector<int>& t, const int vars[4]) const {
    if (var_idx >= 0) return vars[var_idx];
    const int a = left->eval(n, t, vars);
    const int b = right->eval(n, t, vars);
    return t[a * n + b];
  }
};

struct Parser {
  std::string s;
  size_t pos = 0;

  void skip_ws() {
    while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
  }

  std::unique_ptr<Term> parse_expr() {
    auto lhs = parse_atom();
    skip_ws();
    while (pos < s.size() && s[pos] == '*') {
      ++pos;
      auto rhs = parse_atom();
      auto node = std::make_unique<Term>();
      node->left = std::move(lhs);
      node->right = std::move(rhs);
      lhs = std::move(node);
      skip_ws();
    }
    return lhs;
  }

  std::unique_ptr<Term> parse_atom() {
    skip_ws();
    if (pos >= s.size()) throw std::runtime_error("unexpected end of expression");
    if (s[pos] == '(') {
      ++pos;
      auto inner = parse_expr();
      skip_ws();
      if (pos >= s.size() || s[pos] != ')') throw std::runtime_error("missing ')'");
      ++pos;
      return inner;
    }
    const char ch = s[pos++];
    auto leaf = std::make_unique<Term>();
    if (ch == 'x') leaf->var_idx = 0;
    else if (ch == 'y') leaf->var_idx = 1;
    else if (ch == 'z') leaf->var_idx = 2;
    else if (ch == 'w') leaf->var_idx = 3;
    else throw std::runtime_error(std::string("unexpected char: ") + ch);
    return leaf;
  }
};

struct Equation {
  std::unique_ptr<Term> lhs;
  std::unique_ptr<Term> rhs;
  int max_var = 0;  // 1..4
};

int term_max_var(const Term& tm) {
  if (tm.var_idx >= 0) return tm.var_idx + 1;
  return std::max(term_max_var(*tm.left), term_max_var(*tm.right));
}

Equation parse_equation(const std::string& raw) {
  const size_t eq_pos = raw.find('=');
  if (eq_pos == std::string::npos || raw.find('=', eq_pos + 1) != std::string::npos) {
    throw std::runtime_error("equation must contain exactly one '='");
  }
  Parser p1{raw.substr(0, eq_pos), 0};
  auto l = p1.parse_expr();
  p1.skip_ws();
  if (p1.pos != p1.s.size()) throw std::runtime_error("trailing tokens in LHS");

  Parser p2{raw.substr(eq_pos + 1), 0};
  auto r = p2.parse_expr();
  p2.skip_ws();
  if (p2.pos != p2.s.size()) throw std::runtime_error("trailing tokens in RHS");

  const int mv = std::max(term_max_var(*l), term_max_var(*r));
  return Equation{std::move(l), std::move(r), mv};
}

bool holds_equation(int n, const std::vector<int>& t, const Equation& eq) {
  int vars[4] = {0, 0, 0, 0};
  const int lim_y = eq.max_var >= 2 ? n : 1;
  const int lim_z = eq.max_var >= 3 ? n : 1;
  const int lim_w = eq.max_var >= 4 ? n : 1;
  for (int x = 0; x < n; ++x) {
    vars[0] = x;
    for (int y = 0; y < lim_y; ++y) {
      vars[1] = y;
      for (int z = 0; z < lim_z; ++z) {
        vars[2] = z;
        for (int w = 0; w < lim_w; ++w) {
          vars[3] = w;
          if (eq.lhs->eval(n, t, vars) != eq.rhs->eval(n, t, vars)) return false;
        }
      }
    }
  }
  return true;
}

bool search_magma_ast(int n, const Equation& lhs_eq, const Equation& rhs_eq, int idx,
                      std::vector<int>& t, uint64_t& nodes, uint64_t max_nodes) {
  if (idx == n * n) {
    return holds_equation(n, t, lhs_eq) && !holds_equation(n, t, rhs_eq);
  }
  if (++nodes > max_nodes) return false;
  for (int v = 0; v < n; ++v) {
    t[idx] = v;
    if (search_magma_ast(n, lhs_eq, rhs_eq, idx + 1, t, nodes, max_nodes)) return true;
  }
  return false;
}

bool check_magma_witness(int n, const std::vector<int>& t, const std::string& mode) {
  auto op = [&](int a, int b) -> int { return t[a * n + b]; };
  if (mode == "non_assoc_comm") {
    for (int x = 0; x < n; ++x) {
      if (op(x, x) != x) return false;
      for (int y = x + 1; y < n; ++y) {
        if (op(x, y) != op(y, x)) return false;
      }
    }
    for (int x = 0; x < n; ++x)
      for (int y = 0; y < n; ++y)
        for (int z = 0; z < n; ++z)
          if (op(op(x, y), z) != op(x, op(y, z))) return true;
    return false;
  }
  for (int x = 0; x < n; ++x) {
    for (int y = 0; y < n; ++y) {
      if (op(y, op(x, op(y, x))) != x) return false;
    }
  }
  for (int x = 0; x < n; ++x) {
    const int xx = op(x, x);
    if (op(xx, x) != xx) return true;
  }
  return false;
}

bool search_magma(int n, const std::string& mode, int idx, std::vector<int>& t,
                  uint64_t& nodes, uint64_t max_nodes) {
  if (idx == n * n) return check_magma_witness(n, t, mode);
  if (++nodes > max_nodes) return false;
  const int r = idx / n;
  const int c = idx % n;
  if (mode == "non_assoc_comm") {
    if (r == c) {
      t[idx] = r;
      return search_magma(n, mode, idx + 1, t, nodes, max_nodes);
    }
    if (r > c) {
      t[idx] = t[c * n + r];
      return search_magma(n, mode, idx + 1, t, nodes, max_nodes);
    }
  }
  for (int v = 0; v < n; ++v) {
    t[idx] = v;
    if (search_magma(n, mode, idx + 1, t, nodes, max_nodes)) return true;
  }
  return false;
}

std::string json_escape(const std::string& s) {
  std::string out;
  for (char c : s) {
    if (c == '"' || c == '\\') out.push_back('\\');
    out.push_back(c);
  }
  return out;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc < 4) {
    std::cerr << "usage: comb_search <mode> <arg1> <arg2> [arg3] [max_nodes]\n";
    return 2;
  }
  const std::string mode = argv[1];
  uint64_t nodes = 0;

  if (mode == "monotone_ap_perm") {
    const int n = std::atoi(argv[2]);
    const int k = std::atoi(argv[3]);
    const uint64_t max_nodes = argc >= 5 ? std::strtoull(argv[4], nullptr, 10) : 5000000ULL;
    if (n < 1 || n > 64 || k < 3) {
      std::cerr << "invalid n or k\n";
      return 2;
    }
    std::vector<int> cur;
    cur.reserve(n);
    std::vector<bool> used(n, false);
    const bool ok = search_ap_free_perm(n, k, cur, used, nodes, max_nodes);
    std::cout << "{\"mode\":\"monotone_ap_perm\",\"n\":" << n << ",\"k\":" << k
              << ",\"found\":" << (ok ? "true" : "false") << ",\"nodes\":" << nodes
              << ",\"permutation\":[";
    if (ok) {
      for (int i = 0; i < n; ++i) {
        if (i > 0) std::cout << ",";
        std::cout << cur[i];
      }
    }
    std::cout << "]}\n";
    return 0;
  }

  if (mode == "magma_search") {
    const int n = std::atoi(argv[2]);
    const std::string law_mode = argv[3];
    const uint64_t max_nodes = argc >= 5 ? std::strtoull(argv[4], nullptr, 10) : 5000000ULL;
    if (n < 2 || n > 8) {
      std::cerr << "invalid magma order\n";
      return 2;
    }
    if (law_mode != "non_assoc_comm" && law_mode != "eq65_not_eq359") {
      std::cerr << "unknown law_mode: " << law_mode << "\n";
      return 2;
    }
    std::vector<int> table(n * n, 0);
    const bool ok = search_magma(n, law_mode, 0, table, nodes, max_nodes);
    std::cout << "{\"mode\":\"magma_search\",\"n\":" << n << ",\"law_mode\":\""
              << json_escape(law_mode) << "\",\"found\":" << (ok ? "true" : "false")
              << ",\"nodes\":" << nodes << ",\"table\":[";
    if (ok) {
      for (int i = 0; i < n * n; ++i) {
        if (i > 0) std::cout << ",";
        std::cout << table[i];
      }
    }
    std::cout << "]}\n";
    return 0;
  }

  if (mode == "magma_ast") {
    if (argc < 5) {
      std::cerr << "usage: comb_search magma_ast <n> <lhs_eq> <rhs_eq> [max_nodes]\n";
      return 2;
    }
    const int n = std::atoi(argv[2]);
    const std::string lhs_str = argv[3];
    const std::string rhs_str = argv[4];
    const uint64_t max_nodes = argc >= 6 ? std::strtoull(argv[5], nullptr, 10) : 5000000ULL;
    if (n < 2 || n > 8) {
      std::cerr << "invalid magma order\n";
      return 2;
    }
    try {
      const Equation lhs_eq = parse_equation(lhs_str);
      const Equation rhs_eq = parse_equation(rhs_str);
      std::vector<int> table(n * n, 0);
      const bool ok = search_magma_ast(n, lhs_eq, rhs_eq, 0, table, nodes, max_nodes);
      std::cout << "{\"mode\":\"magma_ast\",\"n\":" << n << ",\"lhs_expr\":\""
                << json_escape(lhs_str) << "\",\"rhs_expr\":\"" << json_escape(rhs_str)
                << "\",\"found\":" << (ok ? "true" : "false") << ",\"nodes\":" << nodes
                << ",\"table\":[";
      if (ok) {
        for (int i = 0; i < n * n; ++i) {
          if (i > 0) std::cout << ",";
          std::cout << table[i];
        }
      }
      std::cout << "]}\n";
      return 0;
    } catch (const std::exception& exc) {
      std::cerr << "magma_ast parse error: " << exc.what() << "\n";
      return 2;
    }
  }

  std::cerr << "unknown mode: " << mode << "\n";
  return 2;
}
