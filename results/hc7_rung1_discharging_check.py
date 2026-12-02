#!/usr/bin/env python3
"""Exact rational and exhaustive local check for Theorem 1 of hc7_unconditional_log_treewidth.md."""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product


def max_independent_set_size(n: int, edges: set[tuple[int, int]]) -> int:
    best = 0
    for r in range(1, n + 1):
        for comb in combinations(range(n), r):
            ok = True
            for i in range(r):
                for j in range(i + 1, r):
                    u, v = comb[i], comb[j]
                    if (min(u, v), max(u, v)) in edges:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                best = r
                break
    return best


def canonical_rim(marks: tuple[str, ...]) -> tuple[str, ...]:
    """Canonical form of a 5-cycle marking under dihedral symmetry and swapping A1<->A2."""
    swaps = [
        {"D": "D", "A1": "A1", "A2": "A2", "A0": "A0"},
        {"D": "D", "A1": "A2", "A2": "A1", "A0": "A0"},
    ]
    forms = []
    for mp in swaps:
        mapped = [mp[m] for m in marks]
        for rev in (mapped, list(reversed(mapped))):
            for shift in range(5):
                forms.append(tuple(rev[shift:] + rev[:shift]))
    return min(forms)


def check_four_clean_rims() -> None:
    """Exhaustively enumerate all spanning subgraphs of C5 with 4-way apex markings."""
    c5_edges = [(i, (i + 1) % 5) for i in range(5)]
    c5_edges = [(min(u, v), max(u, v)) for u, v in c5_edges]
    survivors: set[tuple[tuple[tuple[int, int], ...], tuple[str, ...]]] = set()

    # Nodes 0..4 are rim vertices; 5 is apex a; 6 is apex b (5-6 is an edge).
    for mask in range(1 << 5):
        rim_edges = {c5_edges[i] for i in range(5) if (mask >> i) & 1}
        for marks in product(("D", "A1", "A2", "A0"), repeat=5):
            # Build G[N_G(v)] on 7 vertices
            edges = set(rim_edges)
            edges.add((5, 6))
            for i, m in enumerate(marks):
                if m in ("D", "A1"):
                    edges.add((i, 5))
                if m in ("D", "A2"):
                    edges.add((i, 6))
            # Check alpha(G[N_G(v)]) <= 2
            if max_independent_set_size(7, edges) > 2:
                continue
            # Check Delta(G[D]) <= 3 at v (so at most 3 rim vertices in D)
            if sum(1 for m in marks if m == "D") > 3:
                continue
            # Check no degree-1 vertex in complement of G[N_G(v)]
            deg = [0] * 7
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            comp_deg = [6 - d for d in deg]
            if 1 in comp_deg:
                continue
            assert len(rim_edges) == 5, f"Expected full C5 rim, got {rim_edges}"
            survivors.add((tuple(sorted(rim_edges)), canonical_rim(marks)))

    expected = {
        canonical_rim(("D", "D", "D", "A0", "A0")),  # Row 1: same edge twice (H2)
        canonical_rim(("D", "D", "A1", "A0", "A2")),  # Row 2: two edges sharing one end (H3)
        canonical_rim(("D", "A1", "A1", "A2", "A2")),  # Row 3: two disjoint edges (H4+13)
        canonical_rim(("D", "D", "D", "A1", "A1")),  # Row 4: one edge and empty set
    }
    found_marks = {m for _, m in survivors}
    assert found_marks == expected, f"Rim mismatch: found={found_marks}, expected={expected}"

    # Verify direct + double-path payments sum to exactly 1 in every row.
    for row in sorted(found_marks):
        n_single = sum(1 for m in row if m in ("A1", "A2"))
        n_null = sum(1 for m in row if m == "A0")
        n_double = sum(1 for m in row if m == "D")
        pay = Fraction(1, 4) * n_single + Fraction(1, 2) * n_null
        if n_double == 3 and n_single == 2 and n_null == 0:
            pay += Fraction(1, 4) + 2 * Fraction(1, 8)
        assert pay == 1, f"Row {row} received {pay} != 1"


def check_discharging_inequalities() -> None:
    """Verify exact rational bounds for all single/null interior vertices and algebra."""
    # Check single vertices (d >= 6) and null vertices (d >= 7) for d up to 200
    # plus symbolic asymptotic slope checks for all d >= 9.
    for vtype in ("single", "null"):
        d_min = 6 if vtype == "single" else 7
        clean_min = 7 if vtype == "single" else 9
        direct_rate = Fraction(1, 4) if vtype == "single" else Fraction(1, 2)
        for d in range(d_min, 201):
            for s in range(0, d + 1):
                if s <= 1 and d < clean_min:
                    continue
                allowance = Fraction(s, 2) if s >= 2 else Fraction(0)
                budget = Fraction(11, 12) * (d - 6) + allowance
                max_k = d // 2
                for k in range(0, max_k + 1):
                    # Upper bound on forwarding neighbours: at most d - k,
                    # and for single vertices each recipient forces an adjacent non-D slot
                    # (at most 2 recipients per slot), so >= ceil(k/2) additional non-D slots.
                    if vtype == "single":
                        non_d_forced = (k + 1) // 2
                        max_forward = max(0, d - k - non_d_forced)
                    else:
                        max_forward = d - k
                    charge = direct_rate * k + Fraction(1, 12) * max_forward
                    assert charge <= budget, (
                        f"Failure at {vtype}, d={d}, s={s}, k={k}: "
                        f"charge={charge} > budget={budget}"
                    )

    # Asymptotic closed-form checks:
    # Single d >= 8: d/6 <= 11(d-6)/12 <=> 2d <= 11d - 66 <=> 9d >= 66 (holds for d >= 8: 72 >= 66).
    assert 9 * 8 >= 66
    # Null d >= 9: 7d/24 <= 11(d-6)/12 <=> 7d <= 22d - 132 <=> 15d >= 132 (holds for d >= 9: 135 >= 132).
    assert 15 * 9 >= 132

    # Verify final Euler-to-order bound:
    # From X/12 + R/2 <= 2c - 6 and |W| <= c + (9/2)X + (5/2)R:
    # 54*(1/12) = 9/2, 54*(1/2) = 27 >= 5/2, and c + 54*(2c - 6) = 109c - 324.
    assert Fraction(54, 12) == Fraction(9, 2)
    assert Fraction(54, 2) >= Fraction(5, 2)
    assert 1 + 54 * 2 == 109
    assert 54 * 6 == 324


def main() -> None:
    check_four_clean_rims()
    check_discharging_inequalities()
    print("PASS: 4 clean degree-5 rims, exact rational discharging (d<=200 + asymptotic), |W|<=109|C|-324")


if __name__ == "__main__":
    main()
