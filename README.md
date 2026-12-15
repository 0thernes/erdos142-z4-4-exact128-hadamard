# Exact Closure alpha_4((Z/4Z)^4) = 128 & Hadamard Half-Cube Collapse

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-z4-4-exact128-hadamard](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #17 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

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

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `Z4Cap128.lean` and `Z4Cap128/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_z4_4_exact128_hadamard.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
