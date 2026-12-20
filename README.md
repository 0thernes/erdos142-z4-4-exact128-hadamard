# Exact Closure alpha_4((Z/4Z)^4) = 128 & Hadamard Half-Cube Collapse

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-z4-4-exact128-hadamard](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #17 (High-Strangeness Frontier of Erdős Problem #142).

---

## Revised paper and correction

[Current six-page PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Reproduction](REPLICATION.md) · [Verification scope](CLAIMS.md)

A four-term progression in this paper has four distinct terms. In powers of
$\mathbb{Z}/4\mathbb{Z}$ this means $2d\ne0$. The earlier printed condition
$d\ne0$ in Theorem 2.1 also admits $(0,2,0,2)$ modulo four. The Lean
predicate already required a nonzero parity step.

[ahrazzle's contribution](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1)
corrected the condition and added the density argument in Section 5.1.
Corollary 5.5 gives the upper bound **476 in dimension five** by a written
argument with [finite checks](scripts/verify_fiber_bound.py). The Lean results
include the **exact value 128 in dimension four** and the Hadamard-rank bound.
The dimension-five argument lies outside the 18 Lean reports.

Use the full Git commit for the revised paper. The PDF and submission source
under [dist](dist) belong to the earlier edition and retain the old wording.
The software citation records the archived version. No timestamp from that
version authenticates this new edition.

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

See the historical `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `Z4Cap128.lean` and `Z4Cap128/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- [Revised manuscript](paper/main.pdf) and [source](paper/main.tex) with the distinct-term correction. The historical dist files predate the revision.
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
