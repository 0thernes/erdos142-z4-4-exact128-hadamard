"""Dimension-five lower bound by direct verification. Standard Python 3.10+."""
from itertools import combinations

NORMALS = (0, 1, 7, 2, 5, 6, 3, 4,
           1, 16, 2, 7, 22, 21, 4, 19,
           11, 28, 13, 14, 31, 26, 8, 25,
           27, 12, 29, 30, 15, 10, 24, 9)


def add(x, y):
    """Five mod-four coordinates. The low five bits encode the parity vector."""
    return x ^ y ^ (((x & y) & 31) << 5)


def verify():
    fibers = [{q for q in range(8 if p < 8 else 32) if (v & q).bit_count() % 2 == 0}
              for p, v in enumerate(NORMALS)]
    fibers[1].update((9, 11, 13, 15))
    if [len(f) for f in fibers] != [8, 8] + [4] * 6 + [16] * 24:
        raise ValueError("Unexpected fiber sizes")
    diffs = [{x ^ y for x in f for y in f} for f in fibers]
    for p, q in combinations(range(32), 2):
        if (p ^ q) in diffs[p] & diffs[q]:
            raise ValueError(("Incompatible fibers", p, q))
    cap = {p | (q << 5) for p, f in enumerate(fibers) for q in f}
    count = 0
    for a in range(1024):
        for d in range(1024):
            b = add(a, d)
            c = add(b, d)
            e = add(c, d)
            terms = {a, b, c, e}
            if len(terms) == 4:
                count += 1
                if terms <= cap:
                    raise ValueError(("Four-term progression", a, d))
    if (len(cap), count) != (424, 1_015_808):
        raise ValueError((len(cap), count))
    print("424 points, 496 fiber pairs, 1,015,808 ordered progressions, zero violations.")


if __name__ == "__main__":
    verify()
