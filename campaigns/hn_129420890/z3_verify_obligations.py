"""Supplementary Z3 EPR obligation replay for HN 129420890.

Checks all 24 first-order step obligations (1 unique forcing, 5 spine-in-N,
9 FORCED-step preservations under shell-order frontier, and 9 exact-Nat FRESH-step
preservations). These solver checks are exploratory diagnostics only; the authoritative
proof is formalized end-to-end in zero-import Lean 4.33.1 (`Proof.lean`).
"""

from __future__ import annotations

import sys
import z3


def main() -> int:
    elem = z3.DeclareSort("E")
    non_forced = z3.Function("N", elem, elem, elem, z3.BoolSort())
    forced_rel = z3.Function("F", elem, elem, elem, z3.BoolSort())
    lt = z3.Function("lt", elem, elem, z3.BoolSort())

    fy = z3.Function("fy", elem, elem)
    fz = z3.Function("fz", elem, elem)
    fsy = z3.Function("fsy", elem, elem)
    fcy = z3.Function("fcy", elem, elem)
    fu = z3.Function("fu", elem, elem)
    ft = z3.Function("ft", elem, elem)

    def forced_body(rf, a, b, x, y, z, sy, cy, u, t):
        return z3.And(
            rf(y, y, sy),
            rf(sy, y, cy),
            rf(cy, x, u),
            rf(sy, u, t),
            rf(t, z, a),
            rf(y, z, b),
        )

    a, b, c, x, y, z, sy, cy, u, t, w, a1, b1, a2, b2, c1, c2 = z3.Consts(
        "a b c x y z sy cy u t w a1 b1 a2 b2 c1 c2", elem
    )

    def make_axioms(n_fn, f_fn, lt_fn, fy_fn, fz_fn, fsy_fn, fcy_fn, fu_fn, ft_fn):
        rf = lambda i, j, k: z3.Or(n_fn(i, j, k), f_fn(i, j, k))
        return {
            "lt_irrefl": z3.ForAll([a], z3.Not(lt_fn(a, a))),
            "lt_trans": z3.ForAll(
                [a, b, c], z3.Implies(z3.And(lt_fn(a, b), lt_fn(b, c)), lt_fn(a, c))
            ),
            "N_lt": z3.ForAll(
                [a, b, c], z3.Implies(n_fn(a, b, c), z3.And(lt_fn(a, c), lt_fn(b, c)))
            ),
            "func_N": z3.ForAll(
                [a, b, c1, c2], z3.Implies(z3.And(n_fn(a, b, c1), n_fn(a, b, c2)), c1 == c2)
            ),
            "func_F": z3.ForAll(
                [a, b, c1, c2], z3.Implies(z3.And(f_fn(a, b, c1), f_fn(a, b, c2)), c1 == c2)
            ),
            "disj_NF": z3.ForAll(
                [a, b, c1, c2], z3.Not(z3.And(n_fn(a, b, c1), f_fn(a, b, c2)))
            ),
            "inj_N": z3.ForAll(
                [a1, b1, a2, b2, c],
                z3.Implies(
                    z3.And(n_fn(a1, b1, c), n_fn(a2, b2, c)),
                    z3.And(a1 == a2, b1 == b2),
                ),
            ),
            "F_shape": z3.ForAll(
                [a, b, x],
                z3.Implies(
                    f_fn(a, b, x),
                    z3.And(
                        n_fn(fy_fn(a), fy_fn(a), fsy_fn(a)),
                        n_fn(fsy_fn(a), fy_fn(a), fcy_fn(a)),
                        n_fn(fcy_fn(a), x, fu_fn(a)),
                        n_fn(fsy_fn(a), fu_fn(a), ft_fn(a)),
                        n_fn(ft_fn(a), fz_fn(a), a),
                        rf(fy_fn(a), fz_fn(a), b),
                    ),
                ),
            ),
            "sound": z3.ForAll(
                [a, b, x, y, z, sy, cy, u, t, w],
                z3.Implies(
                    z3.And(forced_body(rf, a, b, x, y, z, sy, cy, u, t), rf(a, b, w)),
                    w == x,
                ),
            ),
        }

    ax = make_axioms(non_forced, forced_rel, lt, fy, fz, fsy, fcy, fu, ft)
    rf0 = lambda i, j, k: z3.Or(non_forced(i, j, k), forced_rel(i, j, k))
    a0, b0, x0, y0, z0, sy0, cy0, u0, t0, w0 = z3.Consts(
        "a0 b0 x0 y0 z0 sy0 cy0 u0 t0 w0", elem
    )
    x1, x2, y1, y2, z1, z2, sy1, sy2, cy1, cy2, u1, u2, t1, t2 = z3.Consts(
        "x1 x2 y1 y2 z1 z2 sy1 sy2 cy1 cy2 u1 u2 t1 t2", elem
    )

    results: list[tuple[str, str]] = []

    def check(label: str, extra: list[z3.ExprRef]) -> None:
        solver = z3.Solver()
        solver.set("timeout", 20000)
        for v in ax.values():
            solver.add(v)
        for e in extra:
            solver.add(e)
        res = str(solver.check())
        results.append((label, res))
        print(f"{label}: {res}")

    print(f"z3_version: {z3.get_version_string()}")
    # 1. Unique forcing (1)
    check(
        "unique_forcing",
        [
            forced_body(rf0, a0, b0, x1, y1, z1, sy1, cy1, u1, t1),
            forced_body(rf0, a0, b0, x2, y2, z2, sy2, cy2, u2, t2),
            x1 != x2,
        ],
    )
    # 2. Five left-spine edges in N (5)
    for lbl, triple in [
        ("spine_N_yy_sy", (y0, y0, sy0)),
        ("spine_N_syy_cy", (sy0, y0, cy0)),
        ("spine_N_cyx_u", (cy0, x0, u0)),
        ("spine_N_syu_t", (sy0, u0, t0)),
        ("spine_N_tz_a", (t0, z0, a0)),
    ]:
        check(
            lbl,
            [
                forced_body(rf0, a0, b0, x0, y0, z0, sy0, cy0, u0, t0),
                z3.Not(non_forced(*triple)),
            ],
        )
    # 3. FORCED step preservation under shell-order frontier (9)
    no_larger_a = z3.ForAll(
        [a, b, c], z3.Implies(rf0(a, b, c), z3.Not(z3.And(lt(a0, a), lt(b0, a))))
    )
    f_next = lambda i, j, k: z3.Or(forced_rel(i, j, k), z3.And(i == a0, j == b0, k == x0))
    ax_forced = make_axioms(
        non_forced,
        f_next,
        lt,
        lambda j: z3.If(j == a0, y0, fy(j)),
        lambda j: z3.If(j == a0, z0, fz(j)),
        lambda j: z3.If(j == a0, sy0, fsy(j)),
        lambda j: z3.If(j == a0, cy0, fcy(j)),
        lambda j: z3.If(j == a0, u0, fu(j)),
        lambda j: z3.If(j == a0, t0, ft(j)),
    )
    for nm, prop in ax_forced.items():
        check(
            f"forced_step_{nm}",
            [
                forced_body(rf0, a0, b0, x0, y0, z0, sy0, cy0, u0, t0),
                z3.ForAll([w], z3.Not(rf0(a0, b0, w))),
                no_larger_a,
                z3.Not(prop),
            ],
        )
    # 4. Exact-Nat FRESH step preservation (9)
    n_next = lambda i, j, k: z3.Or(non_forced(i, j, k), z3.And(i == a0, j == b0, k == w0))
    ax_fresh = make_axioms(n_next, forced_rel, lt, fy, fz, fsy, fcy, fu, ft)
    for nm, prop in ax_fresh.items():
        check(
            f"fresh_step_{nm}",
            [
                z3.ForAll([w], z3.Not(rf0(a0, b0, w))),
                z3.ForAll(
                    [x, y, z, sy, cy, u, t],
                    z3.Not(forced_body(rf0, a0, b0, x, y, z, sy, cy, u, t)),
                ),
                lt(a0, w0),
                lt(b0, w0),
                z3.ForAll(
                    [a, b, c],
                    z3.Implies(rf0(a, b, c), z3.And(lt(a, w0), lt(b, w0), lt(c, w0))),
                ),
                z3.Not(prop),
            ],
        )

    total = len(results)
    unsat_count = sum(1 for _, r in results if r == "unsat")
    print(f"SUMMARY: {unsat_count}/{total} UNSAT")
    return 0 if unsat_count == total == 24 else 1


if __name__ == "__main__":
    raise SystemExit(main())
