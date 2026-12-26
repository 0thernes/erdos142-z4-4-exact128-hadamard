# Claims and dependencies

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact 2-adic fiber-difference characterization of 4-AP-free subsets of (Z/4Z)^n for all n >= 1 | Lean 4.35.0 kernel (`Z4Cap128.is4APFree_iff_fiber_diff`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C2 | Explicit 128-element 4-AP-free half-cube cap S128 in (Z/4Z)^4 (known value, [Elsholtz and Pach, Theorem 3.5](https://arxiv.org/pdf/1903.08266)) | Lean 4.35.0 kernel (`Z4Cap128.vp128_pairwise_compat`, `S128_is4APFree`, `S128_card_eq_128`) | Kernel-proved |
| C3 | Clebsch Graph Rigidity in F_2^4: every A of size >= 6 avoiding nonzero differences B admits a single normal v != 0 with <v,d>=1 for all d in B | Lean 4.35.0 kernel (`Z4Cap128.clebsch_indep_le_5`, `f2_4_card_ge_6_halfcube_dom`) | Kernel-proved |
| C4 | Exact value alpha_4((Z/4Z)^4) = 128 via GL(4, F_2) 2-transitivity and pure-kernel list DFS | Lean 4.35.0 kernel (`Z4Cap128.gl4_two_transitive`, `dfs13_init_false`, `alpha4_Z4_4_exact_128`) | Kernel-proved |
| C5 | Hadamard-rank half-cube upper bound m <= (n+1)^2 for all n >= 1 and exclusion of a full family of half-cubes for all n >= 6 | Lean 4.35.0 kernel (`Z4Cap128.hadamard_halfcube_bound`, `no_full_halfcube_n_ge_6`) | Kernel-proved |
| C6 | Dimension four. 61,440 ordered progressions, 65,536 parity subsets and a 13-half-cube refutation | [Oracle](scripts/verify_z4_cap128_oracle.py) with CaDiCaL and drat-trim | Finite computation |
| C7 | Dimension five. Upper bound 476, including 474 in the exceptional case | [Section 5.1](paper/main.pdf), [searches and incidence checks](scripts/verify_fiber_bound.py) and [contributor credit](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1) | Earlier upper bound, written proof with finite checks |
| C8 | At most 24 separable indices in dimension five. If a fiber exceeds 16 there are at most 21 other separable indices | [85 cases](scripts/verify_458.py), [separate DRAT checks](scripts/verify_85_drat.py), Sec. 5.2 and [moment calculation](FiveCensus.lean) | Geometric reduction on paper, finite computation and formal arithmetic |
| C9 | Dimension five upper bound 458 | [Working paper](paper/main.pdf), C8, the two Clebsch cosets and [row budgets](FiveCensus.lean) | Computer-assisted proof. Lean checks the conditional numerical bound and an attaining abstract profile. Actual attainment is unknown here. |
| C10 | Dimension five lower bound 424 | [Binary model](FiveWitness.lean) and [direct check](scripts/verify_424.py) | Lean checks the weight and Boolean fiber test. The identification with group coordinates is written out. |
