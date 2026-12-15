# Honest Verification Boundaries & Limitations — `Z4Cap128`

- Erdős Problem #142 itself remains OPEN; this package closes alpha_4((Z/4Z)^4) = 128 and half-cube structure in (Z/4Z)^n rather than asymptotic bounds on r_k(N) over Z.
- All 18 audited theorems (including both bounds of alpha_4((Z/4Z)^4) = 128 and m <= (n+1)^2 for all n >= 1) are checked inside Lean 4.35.0 and Rust kernel nanoda_bin; the n = 5 refutation of 32 compatible half-cubes is externally verified via CaDiCaL SAT/UNSAT (80.40s).
- Preprint status: not peer reviewed.

## AI-Assistance Disclosure
AI-assisted mathematical exploration, Lean 4 proof engineering, and AMS-LaTeX typesetting were performed under the direction and verification oversight of the author (Alexander Stephen Donahue). All formal theorems are independently machine-checked by Lean 4.35.0, fresh-kernel `leanchecker`, Rust kernel `nanoda_bin`, and independent non-Lean oracles.
