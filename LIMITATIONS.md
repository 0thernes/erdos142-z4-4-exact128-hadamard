# What the checks establish

The core Lean result gives the exact value 128 in dimension four and a rank bound for compatible half-cubes. The exact maximum in dimension five and Erdős #142 remain outside that result.

The dimension-five upper bound of 458 combines a written geometric argument, finite computations and formal numerical lemmas. The Lean row model assumes constraints supplied by the paper. The 458-point profile in that model gives no construction. Both search implementations share the geometric reduction to seven omitted points and the anchored bound of 11. Checking a DRAT proof establishes unsatisfiability of its encoded formula. The correctness of the encoding still requires the argument in Section 5.2.

For the 424-point lower bound, the Lean computation uses five-bit integers and the paper identifies their bits with binary coordinates. A direct group enumeration gives a second check.

Use paper/main.pdf and its exact commit for this working edition. The archived dist files contain the old condition on the step. The Rust kernel receipt and the older timestamps apply only to historical inputs. The preprint has no claim of peer review, priority or independent certification.

AI assistance was used for the mathematics, implementation, verification and exposition.
