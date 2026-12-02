"""Check local curvature inequalities with exact rational arithmetic."""

from fractions import Fraction
from itertools import combinations, product


def check_five_rims():
    rim = tuple(range(5))
    a, b = 5, 6
    rim_edges = {tuple(sorted((i, (i + 1) % 5))) for i in rim}
    adjacent_patterns = set()
    for adjacent in (False, True):
        for mask_a, mask_b in product(range(32), repeat=2):
            edges = set(rim_edges)
            if adjacent:
                edges.add((a, b))
            for vertex in rim:
                if mask_a & (1 << vertex):
                    edges.add((vertex, a))
                if mask_b & (1 << vertex):
                    edges.add((vertex, b))
            if any(all(e not in edges for e in combinations(triple, 2))
                   for triple in combinations(range(7), 3)):
                continue
            if any(sum(vertex in e for e in edges) == 5 for vertex in range(7)):
                continue  # A degree-one vertex in the complement.
            double = (mask_a & mask_b).bit_count()
            single = (mask_a ^ mask_b).bit_count()
            null = 5 - double - single
            if adjacent:
                if double > 3:
                    continue
                adjacent_patterns.add((double, single, null))
            else:
                assert null == 0
    assert adjacent_patterns == {(3, 0, 2), (2, 2, 1), (1, 4, 0), (3, 2, 0)}


def check_payments():
    quarter = Fraction(1, 4)
    fifth = Fraction(1, 5)
    twelfth = Fraction(1, 12)
    half = Fraction(1, 2)
    rate = Fraction(19, 20)
    for d in range(7, 61):
        for k in range(d // 2 + 1):
            for j in range(k + 1):
                blocked = (j + 1) // 2
                single = j * quarter + (k - j) * fifth + (d - k - blocked) * twelfth
                assert single <= rate * (d - 6), (d, k, j, single)
            assert k * fifth <= rate * (d - 6)
            direct_and_relay = k * half + (d - k) * twelfth
            if d >= 9:
                assert direct_and_relay <= rate * (d - 6)
            assert direct_and_relay <= 2 + rate * (d - 6)
    for k in range(4):
        assert k * half + (6 - k) * twelfth <= 2
    assert 2 * quarter <= 1
    for d in range(60, 125):
        assert d * half <= rate * (d - 6)


if __name__ == "__main__":
    check_five_rims()
    check_payments()
    print("PASS: five-rim label patterns and rational payment bounds through degree 60")
