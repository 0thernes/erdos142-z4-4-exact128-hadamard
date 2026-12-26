# Four distinct terms in powers of Z/4Z

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Working paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Replay](REPLICATION.md) · [Claims](CLAIMS.md) · [Scope](LIMITATIONS.md)

**December 26 working edition** · [SHA-256 inventory](MANIFEST.sha256) · [RFC 3161 token](MANIFEST.sha256.tsr) · [Earlier editions](dist/README.md)

## Dimension five

**424 ≤ α₄((ℤ/4ℤ)⁵) ≤ 458.** We study sets containing no arithmetic progression of four pairwise distinct terms. A [424-point construction](FiveWitness.lean) gives the lower bound. The upper bound is a computer-assisted argument with separate [Lean proofs of numerical lemmas](FiveCensus.lean). The exact maximum is undetermined here.

[ahrazzle’s contribution](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1) corrected the distinct-term condition and supplied the density argument giving 476. A nonzero step can have order two, as in (0,2,0,2). The correct condition is $2d\ne0$.

The refinement counts missing directions. Every pair of parity indices must be covered at one endpoint, requiring at least 496 incidences. The [recursive search](scripts/verify_458.py) rules out compatible assignments at 25 points in 85 normalized cases. A [separate SAT encoding](scripts/verify_85_drat.py) verifies 85 refutations without the extra basis test. The formal profile bound assumes the resulting inequalities. The paper gives the reduction from actual sets to these hypotheses.

## Dimension four and the rank bound

The exact maximum is **128**. [Elsholtz and Pach](https://arxiv.org/pdf/1903.08266) established this value in Theorem 3.5 and gave the fiber criterion in Lemma 5.2. The formalization checks both bounds in Lean 4.35.0 without Mathlib. The rank theorem limits a compatible family of half-cubes in dimension n to (n+1)².

## How to cite this edition

Use the full Git commit with the working paper. The software citation and VERSION refer to the 1.0.1 license release. The Lake package retains 1.0.0. The archived files under [dist](dist) predate the correction. Earlier timestamps and the secondary kernel receipt cover only their original inputs. This is a working preprint. The result concerns finite groups and leaves the integer problem Erdős #142 unresolved.

## Lean replay

Run:
```bash
lake build && lake env lean -DwarningAsError=true Z4Cap128/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh Z4Cap128
```

Verbatim `#print axioms` output (`Z4Cap128/VerifyAxioms.lean`):
```text
'Z4Cap128.is4APFree_iff_fiber_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.vp128_pairwise_compat' depends on axioms: [propext]
'Z4Cap128.S128_is4APFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.S128_card_eq_128' depends on axioms: [propext, Quot.sound]
'Z4Cap128.avoids_nonzero_card_le_8' depends on axioms: [propext, Quot.sound]
'Z4Cap128.avoids_triangle_card_le_4' depends on axioms: [propext, Quot.sound]
'Z4Cap128.clebsch_indep_le_5' depends on axioms: [propext, Quot.sound]
'Z4Cap128.avoids_clebsch_basis_card_le_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.f2_4_card_ge_6_halfcube_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.gl4_two_transitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.dfs13_init_false' depends on axioms: [propext]
'Z4Cap128.no_13_halfcubes_on_1_to_13' depends on axioms: [propext, Quot.sound]
'Z4Cap128.alpha4_Z4_4_le_128' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.alpha4_Z4_4_exact_128' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.f2_identity_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.hadamard_halfcube_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z4Cap128.sq_succ_lt_two_pow' depends on axioms: [propext, Quot.sound]
'Z4Cap128.no_full_halfcube_n_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The audit above concerns the core library. [Replication](REPLICATION.md) also tests four solution types and the separate dimension-five lemmas.

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
