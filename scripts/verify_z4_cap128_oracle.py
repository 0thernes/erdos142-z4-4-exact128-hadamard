#!/usr/bin/env python3
"""
Independent Computational Oracle for Pillar 5:
  Exact Closure alpha_4((Z/4Z)^4) = 128 & Universal Hadamard-Rank Half-Cube Collapse.
Verifies:
  1. Explicit 128-element 4-AP-free witness S128 by brute-force over all 256^2 pairs, with 61,440 ordered progressions (7,680 sets);
  2. Exhaustive Pareto frontier of all 65,536 subsets of F_2^4 (confirming zero Pareto-maximal sets
     at sizes 6, 7, 9..15 and exact Clebsch-5 count = 168);
  3. Independent CaDiCaL + drat-trim 's VERIFIED' UNSAT proof of no 13 compatible half-cubes on {1..13};
  4. Exact F_2 Hadamard-rank check Hadamard product of A and A^T equals I_16 with rank_F2(A) = 5 <= 4 + 1 on S128.
"""
import os
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise RuntimeError("Run without -O or -OO. The oracle requires assertions.")
CADICAL = os.environ.get("CADICAL", "cadical")
DRAT_TRIM = os.environ.get("DRAT_TRIM", "drat-trim")

VP128 = [11, 11, 5, 5, 7, 7, 1, 1, 3, 3, 9, 9, 13, 13, 15, 15]


def dot4(a: int, b: int) -> int:
    return bin(a & b).count("1") & 1


def verify_witness_128():
    # Build S128 in (Z/4Z)^4 represented as 4-tuples in {0,1,2,3}^4
    S = set()
    for p in range(16):
        vp = VP128[p]
        for q in range(16):
            if dot4(vp, q) == 0:
                x = tuple(((p >> i) & 1) + 2 * ((q >> i) & 1) for i in range(4))
                S.add(x)
    assert len(S) == 128, f"Expected 128, got {len(S)}"

    # Brute-force check ALL 4-APs (a, a+d, a+2d, a+3d) with all 4 distinct
    elems = [tuple((m >> (2 * i)) & 3 for i in range(4)) for m in range(256)]
    total_4aps = 0
    violations = 0
    for a in elems:
        for d in elems:
            p0 = a
            p1 = tuple((a[i] + d[i]) & 3 for i in range(4))
            p2 = tuple((a[i] + 2 * d[i]) & 3 for i in range(4))
            p3 = tuple((a[i] + 3 * d[i]) & 3 for i in range(4))
            if len({p0, p1, p2, p3}) == 4:
                total_4aps += 1
                if p0 in S and p1 in S and p2 in S and p3 in S:
                    violations += 1
    assert violations == 0, f"Found {violations} 4-AP violations!"
    # Each coset has four starting points and two generators of order four.
    if total_4aps != 256 * (256 - 16) or total_4aps // 8 != 7680:
        raise ValueError("Incorrect enumeration of distinct progressions")
    print(f"[PASS] S128 brute-force: |S128| = {len(S)}, ordered 4-APs checked = {total_4aps}, unordered = {total_4aps // 8}, violations = 0")


def verify_f2_4_pareto():
    # For each subset A of F_2^4 (bitmask 0..65535), compute avoided nonzero differences B(A).
    # For every size k >= 6, check that A is dominated by some half-cube normal v != 0 with <v,d>=1 for all d in B(A).
    # Also count exact Pareto-maximal avoided-diff sets B!
    max_card_for_B = {}
    visited = 0
    for mask in range(65536):
        visited += 1
        c = mask.bit_count()
        # Compute diff mask: bit d is 1 iff d in A ^ A
        diff = 0
        m = mask
        while m:
            lb = m & -m
            a = lb.bit_length() - 1
            m2 = m ^ lb
            while m2:
                lb2 = m2 & -m2
                b = lb2.bit_length() - 1
                diff |= 1 << (a ^ b)
                m2 ^= lb2
            m ^= lb
        avoid = 0xFFFE ^ diff  # nonzero avoided diffs (bits 1..15)
        if c > max_card_for_B.get(avoid, -1):
            max_card_for_B[avoid] = c
        if c >= 6:
            # Verify half-cube normal exists
            ok = False
            for v in range(1, 16):
                good = True
                av = avoid
                while av:
                    lb = av & -av
                    d = lb.bit_length() - 1
                    if dot4(v, d) == 0:
                        good = False
                        break
                    av ^= lb
                if good:
                    ok = True
                    break
            assert ok, f"Counterexample to F_2^4 Clebsch Rigidity at mask={mask}, card={c}!"

    if visited != 65536:
        raise ValueError("Incomplete parity subset enumeration")

    # Filter to Pareto-maximal (avoid, card) pairs: no avoid' > avoid with card' >= card and no avoid' >= avoid with card' > card
    pareto = []
    items = list(max_card_for_B.items())
    for av, c in items:
        dom = False
        for av2, c2 in items:
            if (av2 != av or c2 != c) and (av & av2) == av and c2 >= c:
                dom = True
                break
        if not dom:
            pareto.append((c, av))
    by_size = {}
    for c, av in pareto:
        by_size[c] = by_size.get(c, 0) + 1
    assert by_size == {16: 1, 8: 15, 5: 168, 4: 35, 2: 15, 1: 1}, f"Unexpected Pareto frontier: {by_size}"
    print(f"[PASS] Exhaustive 65,536-subset F_2^4 Pareto frontier: {sorted(by_size.items(), reverse=True)}")


def verify_hadamard_rank():
    # A has ones on its diagonal. For i != j, A[i,j] and A[j,i] cannot both be one.
    A = [[1 ^ dot4(VP128[i], i ^ j) for j in range(16)] for i in range(16)]
    for i in range(16):
        assert A[i][i] == 1
        for j in range(16):
            if i != j:
                assert A[i][j] * A[j][i] == 0
    # Compute rank over F_2 via Gaussian elimination
    rows = [sum(A[i][j] << j for j in range(16)) for i in range(16)]
    basis = []
    for r in rows:
        x = r
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    rk = len(basis)
    assert rk == 5, f"Expected rank five for this witness, got {rk}"
    print(f"[PASS] S128 Hadamard matrix A o A^T = I_16 verified: rank_F2(A) = {rk} <= n+1 = 5")


def verify_proof(result):
    lines = (result.stdout + "\n" + result.stderr).splitlines()
    status = [line.split() for line in lines if line.split()[:1] == ["s"]]
    if result.returncode != 0 or status != [["s", "VERIFIED"]]:
        raise ValueError(f"DRAT checker failed: {status}")


def verify_unsat_13_drat():
    # Encode existence of 13 pairwise compatible half-cubes on {1..13} with <v_p, p> = 1 into CNF
    # Variables: x(p, v) for p in 1..13, v in 1..15 -> 13*15 = 195 vars
    def var(p, v):
        return (p - 1) * 15 + v

    clauses = []
    for p in range(1, 14):
        valid = [v for v in range(1, 16) if dot4(v, p) == 1]
        clauses.append([var(p, v) for v in valid])
        for v in range(1, 16):
            if dot4(v, p) == 0:
                clauses.append([-var(p, v)])
        for i in range(len(valid)):
            for j in range(i + 1, len(valid)):
                clauses.append([-var(p, valid[i]), -var(p, valid[j])])
    for p1 in range(1, 14):
        for p2 in range(p1 + 1, 14):
            d = p1 ^ p2
            for v1 in range(1, 16):
                if dot4(v1, p1) == 1 and dot4(v1, d) == 0:
                    for v2 in range(1, 16):
                        if dot4(v2, p2) == 1 and dot4(v2, d) == 0:
                            clauses.append([-var(p1, v1), -var(p2, v2)])

    with tempfile.TemporaryDirectory() as td:
        cnf_path = os.path.join(td, "hc13.cnf")
        drat_path = os.path.join(td, "hc13.drat")
        with open(cnf_path, "w") as f:
            f.write(f"p cnf {13*15} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        t0 = time.time()
        p_sat = subprocess.run(
            [CADICAL, "--binary=false", cnf_path, drat_path],
            capture_output=True, text=True
        )
        t_sat = time.time() - t0
        assert p_sat.returncode == 20, f"Expected UNSAT (20), got {p_sat.returncode}"
        if not os.path.isfile(drat_path) or not os.path.getsize(drat_path):
            raise ValueError("Missing or empty proof")
        t1 = time.time()
        p_drat = subprocess.run(
            [DRAT_TRIM, cnf_path, drat_path],
            capture_output=True, text=True
        )
        t_drat = time.time() - t1
        verify_proof(p_drat)
        print(f"[PASS] Independent SAT+DRAT check (13 half-cubes on {{1..13}}): CaDiCaL UNSAT in {t_sat:.3f}s, drat-trim s VERIFIED in {t_drat:.3f}s")


def main():
    verify_witness_128()
    verify_f2_4_pareto()
    verify_hadamard_rank()
    verify_unsat_13_drat()
    print("ALL PILLAR 5 INDEPENDENT ORACLE CHECKS PASSED!")


if __name__ == "__main__":
    main()
