# Statement correspondence

The core library and the numerical profile have different hypotheses.

- `Is4APFree S` directly prohibits all nontrivial 4-APs `(a, a+d, a+2d, a+3d)` in `(Z/4Z)^n` with pairwise distinct terms (`2d != 0`, i.e. nonzero parity step).
- `alpha4_Z4_4_exact_128` states both membership of the specific 128-point witness S128 in the admissible class and the universal upper bound (`forall S, Is4APFree S -> cardZ4_4 S <= 128`) over all 2^256 subsets of `(Z/4Z)^4`.
- `hadamard_halfcube_bound` and `no_full_halfcube_n_ge_6` quantify universally over all dimensions `n >= 1` (`n >= 6`) and all `HalfCubeCompatible p v` configurations.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Z4Cap128.Challenge.is4APFree_iff_fiber_diff_target`
- `Z4Cap128.Challenge.alpha4_Z4_4_exact_128_target`
- `Z4Cap128.Challenge.hadamard_halfcube_bound_target`
- `Z4Cap128.Challenge.no_full_halfcube_n_ge_6_target`

The replay builds examples with all implicit parameters and hypotheses from the template, supplies each complete solution term and requires Lean to reject a control with result type False. The solution never imports the template.

## Separate numerical results

FiveCensus.lean works with a list of rows. Its input is a row classification with explicit inequalities, the pair coverage lower bound and limits on counts. Its output bounds the sum of row sizes. The geometric inputs, the affine normalization and the Clebsch enumeration are justified separately. The row example makes no assertion that the rows arise simultaneously from a progression-free set.

FiveWitness.lean computes membership and missing differences on five-bit integers. The correspondence with the general vector model uses the paper's binary encoding.
