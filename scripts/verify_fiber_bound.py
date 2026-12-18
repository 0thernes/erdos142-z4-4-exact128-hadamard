#!/usr/bin/env python3
"""Check the two four-dimensional searches used in the dimension-five bound."""
from fractions import Fraction
from itertools import combinations
from math import comb


def density_bound(n: int) -> Fraction:
    size = 1 << n
    length = n + 1 - n % 2
    heavy = min(size, (n + 1) ** 2)
    return Fraction(1, 2) - Fraction(size - heavy, 2 * length * size) + Fraction(1, 2 * size)


def anchored(points: set[int]) -> bool:
    """Choose v_p with v_p.p = 1, forbidding v_p.q = v_q.p = 1."""
    odd = {p: {v for v in range(1, 16) if (v & p).bit_count() % 2} for p in points}

    def extend(options: dict[int, set[int]]) -> bool:
        if not options:
            return True
        p = min(options, key=lambda q: len(options[q]))
        for v in options[p]:
            remaining = {q: choices - odd[p] if v in odd[q] else choices
                         for q, choices in options.items() if q != p}
            if extend(remaining):
                return True
        return False

    return extend(odd)


def circuit_cap(rank: int) -> int:
    """On one coset the forbidden steps are a basis and its sum."""
    size = 1 << rank
    steps = [1 << i for i in range(rank)] + [size - 1]
    for count in range(size // 2, 0, -1):
        for subset in combinations(range(size), count):
            if all(x ^ d not in subset for x in subset for d in steps):
                return count
    raise ValueError("Even a singleton failed")


def main():
    for a in range(4):
        for d in range(4):
            terms = tuple((a + k * d) % 4 for k in range(4))
            if (len(set(terms)) == 4) != (2 * d % 4 != 0):
                raise ValueError((a, d, terms))
    expected = (Fraction(33, 64), Fraction(55, 112), Fraction(839, 1792))
    if tuple(density_bound(n) for n in (5, 6, 7)) != expected:
        raise ValueError("Unexpected odd-cycle bounds")

    caps = [circuit_cap(r) * (32 >> r) for r in (2, 4)]
    if caps != [8, 10]:
        raise ValueError(caps)
    light = max(caps)
    nonzero = set(range(1, 16))
    for omitted in ({1, 2, 3}, {1, 2, 4}):
        if anchored(nonzero - omitted):
            raise ValueError(f"Compatible assignment outside {omitted}")
    if not anchored(nonzero - {1, 2, 3, 4}):
        raise ValueError("Missing positive control at size 11")

    # Count incidences with a nonzero point and with an affine triple.
    planes = [{x for x in range(32) if (x & v).bit_count() % 2 == b}
              for v in range(1, 32) for b in range(2)]
    through_zero = [h for h in planes if 0 in h]
    degrees = {sum(x in h for h in through_zero) for x in range(1, 32)}
    triples = {sum(set(t) <= h for h in planes) for t in combinations(range(32), 3)}
    if degrees != {15} or triples != {7} or len(through_zero) != 31:
        raise ValueError("Unexpected hyperplane incidence counts")
    if (32 - 5) * comb(4, 3) <= 7 * comb(5, 3):
        raise ValueError("Five light fibers were not ruled out")

    heavy = len(through_zero) * 11 // 15
    exceptional = 32 + heavy * 16 + (31 - heavy) * light
    ordinary = 26 * 16 + 6 * light
    if (exceptional, ordinary) != (474, 476):
        raise ValueError((exceptional, ordinary))
    print("[PASS] Anchored maximum 11, dimension-five upper bounds 474 and 476")


if __name__ == "__main__":
    main()
