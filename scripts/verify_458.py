"""Finite checks for the dimension-five bound of 458. Python 3.10+, no packages."""
from itertools import combinations

from pathlib import Path
from runpy import run_path

anchored = run_path(str(Path(__file__).with_name("verify_fiber_bound.py")))["anchored"]

V = set(range(32))
PLANES = [frozenset(x for x in V if (x & v).bit_count() % 2 == b)
          for v in range(1, 32) for b in (0, 1)]


def fits(domains):
    """Choose one incident plane per point, excluding mutual containment."""
    if not domains:
        return True
    p = min(domains, key=lambda x: len(domains[x]))
    if not domains[p] or len(set().union(*domains.values())) < len(domains):
        return False
    for plane in domains[p]:
        rest = {q: tuple(k for k in choices if q not in plane or p not in k)
                for q, choices in domains.items() if q != p}
        if fits(rest):
            return True
    return False


def eligible(p, h, holes):
    if p not in h:
        return False
    missing = h & holes
    if len(missing) != 4:
        return len(missing) > 4
    span = {0}
    for x in missing:
        span |= {y ^ x ^ p for y in span}
    return len(span) < 16  # four omitted vectors cannot form a basis


def check_ordinary():
    nonzero = set(range(1, 16))
    for omit in ({1, 2, 3}, {1, 2, 4}, {1, 2, 4, 8}):
        if anchored(nonzero - omit):
            raise ValueError(("anchored obstruction failed", omit))
    if not anchored(nonzero - {1, 2, 3, 4}):
        raise ValueError("11-point anchored control failed")
    planes = [h for h in PLANES if 0 in h]
    if len(planes) != 31 or {len(h) for h in PLANES} != {16}:
        raise ValueError("Plane size")
    if {sum(p in h for h in planes) for p in V - {0}} != {15}:
        raise ValueError("Point degree")
    if {sum(x in h and y in h for h in planes) for x,y in combinations(V - {0}, 2)} != {7}:
        raise ValueError("Pair degree")
    counts = []
    for r in (3, 4, 5):
        base = {0, *(1 << i for i in range(r))}
        count = 0
        for extra in combinations(set(range(1 << r)) - base, 7 - len(base)):
            holes = base | set(extra)
            options = {p: tuple(h for h in PLANES if eligible(p, h, holes))
                       for p in V - holes}
            if fits(options):
                raise ValueError(("compatible 25-point set", holes))
            count += 1
        counts.append(count)
    if counts != [4, 55, 26] or len(set(PLANES)) != 62:
        raise ValueError(counts)
    holes = set(range(8))
    if not fits({p: tuple(h for h in PLANES if eligible(p, h, holes))
                 for p in V - holes}):
        raise ValueError("24-point control failed")
    print("No compatible 25-point family in 4 + 55 + 26 cases. Control at 24 passed.")


def sums(a, b):
    return {x ^ y for x in a for y in b}


def check_lights():
    steps = {1, 2, 4, 8, 15}
    sets = {k: [a for a in combinations(range(16), k) if sums(a, a).isdisjoint(steps)]
            for k in (4, 5, 6)}
    if [len(sets[k]) for k in (4, 5, 6)] != [120, 16, 0]:
        raise ValueError("Clebsch enumeration")
    for k in (4, 5):
        values = [len(sums(a, a) | sums(b, b)) + len(sums(a, b))
                  for a in sets[5] for b in sets[k]]
        if min(values) != 22:
            raise ValueError((k, min(values)))
        print("Sizes 5 and", k, "pairs", len(values), "minimum difference count", min(values))


if __name__ == "__main__":
    check_lights()
    check_ordinary()
