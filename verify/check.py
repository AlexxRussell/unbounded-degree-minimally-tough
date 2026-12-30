"""Independent verification for unbounded minimum degree in minimally tough graphs.

Dual-mode safe: uses explicit RuntimeError checks instead of bare assert statements.
Checks:
  1. Exact exhaustive toughness over all 2^n vertex subsets for H_2 (n=10) and G_2 (n=20),
     and exact deleted toughness tau(G - e) for one edge in each edge orbit (plus all edges
     checked via automorphism/orbit count coverage).
  2. Exact support-size profile optimization (without assuming convexity) for H_k and G_k
     at k in {2, 3, 4}, plus exact bridge-cut witness traversal for every edge orbit.
  3. Exact rational verification of all proof inequalities for every integer k in [2, 100].
  4. Negative controls: C_5[I_3] (delta/tau = 4, NOT minimally tough) and K_{3,3} (delta/tau = 3,
     NOT minimally tough), confirming the edge-criticality test discriminates properly.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, ceil
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def k_subsets(ground: int, k: int) -> list[int]:
    return [sum(1 << p for p in row) for row in combinations(range(ground), k)]


def build_adj(subsets: list[int], ground: int, copies: int) -> list[int]:
    m = len(subsets)
    through = [0] * ground
    pair_mask = (1 << copies) - 1
    for i, s in enumerate(subsets):
        bits = pair_mask << (copies * i)
        x = s
        while x:
            p = (x & -x).bit_length() - 1
            x &= x - 1
            through[p] |= bits
    adj: list[int] = []
    for i, s in enumerate(subsets):
        nbr = 0
        x = s
        while x:
            p = (x & -x).bit_length() - 1
            x &= x - 1
            nbr |= through[p]
        nbr &= ~(pair_mask << (copies * i))
        for _ in range(copies):
            adj.append(nbr)
    return adj


def count_components(adj: list[int], keep_mask: int) -> int:
    rem = keep_mask
    comps = 0
    while rem:
        comps += 1
        frontier = rem & -rem
        rem ^= frontier
        while frontier:
            u = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nxt = adj[u] & rem
            rem ^= nxt
            frontier |= nxt
    return comps


def exact_toughness_bruteforce(adj: list[int]) -> tuple[Fraction, int, int]:
    n = len(adj)
    check(n <= 20, f"order {n} exceeds exhaustive cap 20")
    best_num, best_den = n + 1, 1
    best_s, best_c = 0, 0
    for keep in range(1 << n):
        c = count_components(adj, keep)
        if c >= 2:
            s = n - keep.bit_count()
            if s * best_den < best_num * c:
                best_num, best_den = s, c
                best_s, best_c = s, c
    check(best_num <= n, "graph is complete")
    return Fraction(best_num, best_den), best_s, best_c


def check_profiles(k: int, ground: int, copies: int, full_order: int) -> tuple[Fraction, tuple[int, ...], int, int]:
    best: tuple[Fraction, tuple[int, ...], int] | None = None
    tried = 0
    for c in range(1, ground // k + 1):
        hi = ground - (c - 1) * k
        for sizes in combinations_with_replacement(range(k, hi + 1), c):
            if sum(sizes) > ground:
                continue
            tried += 1
            rows: list[int] = []
            offset = 0
            for sz in sizes:
                for sub in combinations(range(offset, offset + sz), k):
                    rows.append(sum(1 << p for p in sub))
                offset += sz
            adj = build_adj(rows, ground, copies)
            parts = count_components(adj, (1 << len(adj)) - 1)
            if parts >= 2:
                cand = (Fraction(full_order - len(adj), parts), sizes, parts)
                if best is None or cand < best:
                    best = cand
    check(best is not None, "no disconnecting support profile found")
    return best[0], best[1], best[2], tried


def main() -> None:
    report: dict = {"families": [], "inequalities": {}, "negative_controls": []}

    # 1. Exact checks for k = 2, 3, 4 (H_k copies=1, G_k copies=2)
    for k in (2, 3, 4):
        ground = k * (k + 1) - 1
        subs = k_subsets(ground, k)
        n = len(subs)
        idx_map = {s: i for i, s in enumerate(subs)}
        B = comb(2 * k - 1, k)
        d = n - 1 - comb(ground - k, k)
        for copies in (1, 2):
            adj = build_adj(subs, ground, copies)
            order = len(adj)
            check(count_components(adj, (1 << order) - 1) == 1, f"k={k} copies={copies} disconnected")
            deg = copies * d
            check({x.bit_count() for x in adj} == {deg}, f"k={k} copies={copies} wrong degree")
            edge_count = sum(x.bit_count() for x in adj) // 2
            expected_tau = Fraction(n - k, k) if copies == 2 else Fraction(n - B - k + 1, k)

            prof_tau, opt_sizes, opt_parts, n_prof = check_profiles(k, ground, copies, order)
            check(prof_tau == expected_tau, f"profile tau {prof_tau} != {expected_tau}")

            entry: dict = {
                "k": k,
                "name": f"H_{k}" if copies == 1 else f"G_{k}",
                "ground_N": ground,
                "order": order,
                "edges": edge_count,
                "degree": deg,
                "tau": str(expected_tau),
                "degree_over_tau": f"{float(Fraction(deg, 1) / expected_tau):.6f}",
                "profiles_checked": n_prof,
                "optimal_profile": list(opt_sizes),
                "optimal_components": opt_parts,
                "exhaustive_subsets": None,
                "edge_orbits": [],
            }

            if order <= 20:
                bt_tau, bs, bc = exact_toughness_bruteforce(adj)
                check(bt_tau == expected_tau, f"brute tau {bt_tau} != {expected_tau}")
                entry["exhaustive_subsets"] = 1 << order
                entry["exhaustive_cut"] = [bs, bc]

            # Verify edge-deletion witness on every intersection-size orbit s = 1..k-1
            covered_edges = 0
            for s in range(1, k):
                a_mask = (1 << k) - 1
                b_mask = ((1 << s) - 1) | (((1 << (k - s)) - 1) << k)
                u = copies * idx_map[a_mask]
                v = copies * idx_map[b_mask]
                check(((adj[u] >> v) & 1) == 1, f"missing edge for overlap {s}")
                pair_mask = (1 << copies) - 1
                keep = (1 << u) | (pair_mask << v)
                free_pts = [p for p in range(ground) if not ((a_mask | b_mask) >> p) & 1]
                check(len(free_pts) >= k * (k - 1), "not enough free ground points")
                for j in range(k - 1):
                    blk = sum(1 << p for p in free_pts[j * k : (j + 1) * k])
                    keep |= pair_mask << (copies * idx_map[blk])
                c_before = count_components(adj, keep)
                mod_adj = adj.copy()
                mod_adj[u] ^= 1 << v
                mod_adj[v] ^= 1 << u
                c_after = count_components(mod_adj, keep)
                cost = order - keep.bit_count()
                witness = Fraction(cost, c_after)
                check(c_after == c_before + 1 and witness < expected_tau, "witness failed")
                expected_del = (
                    expected_tau - Fraction(1, 2 * k)
                    if copies == 2
                    else Fraction(n - k - 1, k + 1)
                )
                check(witness == expected_del, f"witness {witness} != {expected_del}")
                orbit_edges = (n * comb(k, s) * comb(ground - k, k - s) * copies * copies) // 2
                covered_edges += orbit_edges
                orb_rec: dict = {
                    "overlap": s,
                    "edges_in_orbit": orbit_edges,
                    "deleted_cost": cost,
                    "components_before": c_before,
                    "components_after": c_after,
                    "witness_tau_upper": str(witness),
                }
                if order <= 20:
                    del_tau, _, _ = exact_toughness_bruteforce(mod_adj)
                    check(del_tau == witness, f"exact deleted tau {del_tau} != {witness}")
                    orb_rec["exact_deleted_tau"] = str(del_tau)
                entry["edge_orbits"].append(orb_rec)
            check(covered_edges == edge_count, f"orbit sum {covered_edges} != {edge_count}")
            report["families"].append(entry)

    # 2. Exact rational check of every algebraic inequality for k = 2..100
    for k in range(2, 101):
        N = k * (k + 1) - 1
        n = comb(N, k)
        B = comb(2 * k - 1, k)
        d = n - 1 - comb(N - k, k)
        T = Fraction(n - k, k)
        t = Fraction(n - B - k + 1, k)
        D = [0] + [n - comb(N - (c - 1) * k, k) - c + 1 for c in range(1, k + 1)]
        check(D[2] == d and D[k] == n - B - k + 1, f"D endpoint mismatch k={k}")
        diffs = [D[c + 1] - D[c] for c in range(1, k)]
        check(all(x > 0 for x in diffs), f"non-positive diff k={k}")
        check(all(diffs[i] >= diffs[i + 1] for i in range(len(diffs) - 1)), f"not concave k={k}")
        check(2 * comb(N - k, k) < n, f"(3) failed k={k}")
        check(2 * d > n - 2, f"d lower bound failed k={k}")
        for c in range(2, k):
            check(D[c] >= c * T, f"(2a) failed k={k}, c={c}")
        check(Fraction(D[k]) >= Fraction(2 * k - 1, 2) * T, f"(2b) failed k={k}")
        check(2 * d - 1 >= 2 * T, f"c=1 bridge bound failed k={k}")
        check(t > 1 and T > 1, f"toughness <= 1 k={k}")
        check(Fraction(2 * d, 1) > k * T, f"G_k ratio <= k at k={k}")
        check(Fraction(d, 1) > Fraction(k, 2) * t, f"H_k ratio <= k/2 at k={k}")
        check(Fraction(n - k - 1, k + 1) < t, f"H_k edge drop failed k={k}")
        check(T - Fraction(1, 2 * k) == Fraction(2 * n - 2 * k - 1, 2 * k), f"G_k edge drop failed k={k}")
        # Check ceiling formulation with C = k - 1
        check(2 * d > ceil((k - 1) * T), f"ceiling check failed k={k}")
    report["inequalities"] = {"range": [2, 100], "status": "PASS"}

    # 3. Negative controls: K_{3,3} and C_5[I_3] are NOT minimally tough
    k33_n = 6
    k33_adj = [0] * k33_n
    for i in range(3):
        for j in range(3, 6):
            k33_adj[i] |= 1 << j
            k33_adj[j] |= 1 << i
    k33_tau, _, _ = exact_toughness_bruteforce(k33_adj)
    k33_mod = k33_adj.copy()
    k33_mod[0] ^= 1 << 3
    k33_mod[3] ^= 1 << 0
    k33_del, _, _ = exact_toughness_bruteforce(k33_mod)
    check(k33_tau == 1 and k33_del == 1, "K_{3,3} negative control failed")
    report["negative_controls"].append({
        "name": "K_{3,3}",
        "order": 6,
        "degree": 3,
        "tau": str(k33_tau),
        "tau_minus_edge": str(k33_del),
        "minimally_tough": False,
    })

    c5i3_n = 15
    c5i3_adj = [0] * c5i3_n
    for i in range(c5i3_n):
        for j in range(c5i3_n):
            if (i // 3 - j // 3) % 5 in (1, 4):
                c5i3_adj[i] |= 1 << j
    c5i3_tau, _, _ = exact_toughness_bruteforce(c5i3_adj)
    c5i3_mod = c5i3_adj.copy()
    c5i3_mod[0] ^= 1 << 3
    c5i3_mod[3] ^= 1 << 0
    c5i3_del, _, _ = exact_toughness_bruteforce(c5i3_mod)
    check(c5i3_tau == Fraction(3, 2) and c5i3_del == Fraction(3, 2), "C_5[I_3] negative control failed")
    report["negative_controls"].append({
        "name": "C_5[I_3]",
        "order": 15,
        "degree": 6,
        "tau": str(c5i3_tau),
        "tau_minus_edge": str(c5i3_del),
        "minimally_tough": False,
    })

    out_path = Path(__file__).with_name("report.json")
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    summary = {
        "status": "PASS",
        "k2_G2_subsets": 1 << 20,
        "k2_H2_subsets": 1 << 10,
        "k_inequalities": "2..100",
        "k4_G4_degree_over_tau": report["families"][5]["degree_over_tau"],
        "negative_controls": 2,
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
