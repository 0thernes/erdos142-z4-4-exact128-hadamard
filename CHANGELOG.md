# Changelog

## Working paper, 26 December 2026

- Give a dimension-five construction of size 424 and derive the upper bound 458 using missing directions, two Clebsch cosets and 85 affine cases. Add a separate SAT encoding, verified refutations, positive controls and formal numerical lemmas.
- Credit Elsholtz and Pach for the known dimension-four value. Correct the coordinate change and remove a claim of sharpness for the general rank bound.
- Check all 65,536 subsets including the empty set, reject inconsistent DRAT verdicts and validate complete solution types. Track current files separately from the earlier checksum list.

## Previous revision of 20 December 2026

- Publish the paper with the four-distinct-term condition and the [density argument contributed by ahrazzle](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1). Keep both archived dist artifacts unchanged.
- Separate the written upper bound of 476 from the Lean proof of the exact dimension-four result. Check the two finite searches and compare all 18 printed Lean dependency reports in CI.
- Resolve the dimension-four oracle tools through the environment, reject disabled assertions and require both a successful proof checker exit and its verification marker.

## [1.0.1] - 2026-12-15

The release aligned the license text with the standard Apache 2.0 license.
The proofs, computational checks and manuscript are unchanged from version 1.0.0.
The Lake package retains its original version, 1.0.0.

Cite [the archived software](https://doi.org/10.5281/zenodo.25241446) at commit
[`eb82663522b1`](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/tree/eb82663522b196bd405c1bba567dc22cb70f5b89).
The archive retains the 1.0.0 labels in `CITATION.cff` and `VERSION`.
The main branch corrects both labels to match the tag and deposit.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`Z4Cap128`) resolving Anomaly #17 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_z4_cap128_oracle.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_z4_4_exact128_hadamard.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
