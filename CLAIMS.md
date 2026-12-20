# Claims Ledger — `Z4Cap128`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomaly #17 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact 2-adic fiber-difference characterization of 4-AP-free subsets of (Z/4Z)^n for all n >= 1 | Lean 4.35.0 kernel (`Z4Cap128.is4APFree_iff_fiber_diff`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C2 | Explicit 128-element 4-AP-free half-cube cap S128 in (Z/4Z)^4 (surpassing prior 120 record by +8) | Lean 4.35.0 kernel (`Z4Cap128.vp128_pairwise_compat`, `S128_is4APFree`, `S128_card_eq_128`) | Kernel-proved |
| C3 | Clebsch Graph Rigidity in F_2^4: every A of size >= 6 avoiding nonzero differences B admits a single normal v != 0 with <v,d>=1 for all d in B | Lean 4.35.0 kernel (`Z4Cap128.clebsch_indep_le_5`, `f2_4_card_ge_6_halfcube_dom`) | Kernel-proved |
| C4 | Complete exact closure alpha_4((Z/4Z)^4) = 128 via GL(4, F_2) 2-transitivity and pure-kernel list DFS | Lean 4.35.0 kernel (`Z4Cap128.gl4_two_transitive`, `dfs13_init_false`, `alpha4_Z4_4_exact_128`) | Kernel-proved (both lower & upper bounds!) |
| C5 | Universal Hadamard-rank half-cube ceiling m <= (n+1)^2 for all n >= 1 and full half-density collapse for all n >= 6 | Lean 4.35.0 kernel (`Z4Cap128.hadamard_halfcube_bound`, `no_full_halfcube_n_ge_6`) | Kernel-proved |
| C6 | Dimension four. 61,440 ordered progressions, 65,536 parity subsets and a 13-half-cube refutation | [Oracle](scripts/verify_z4_cap128_oracle.py) with CaDiCaL and drat-trim | Finite computation |
| C7 | Dimension five. Upper bound 476, including 474 in the exceptional case | [Section 5.1](paper/main.pdf), [searches and incidence checks](scripts/verify_fiber_bound.py) and [contributor credit](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1) | Written proof with finite checks, outside Lean |
