# Replaying the working edition

Use Python 3.12, Lean 4.35.0, and a clean checkout at the commit under study. The Lean code uses no Mathlib.

## 1. Core and numerical lemmas

~~~sh
set -eu
lake build
lake env lean -DwarningAsError=true Z4Cap128/VerifyAxioms.lean > actual-core.txt
diff -u axioms.txt actual-core.txt
lake env lean -DwarningAsError=true lean/Solution.lean
lake env leanchecker --fresh Z4Cap128
python3 -I -B -O scripts/verify_proofs.py
lake env lean -DwarningAsError=true FiveCensus.lean > actual-census.txt
lake env lean -DwarningAsError=true FiveWitness.lean >> actual-census.txt
diff -u census-axioms.txt actual-census.txt
~~~

Expect 18 core dependency reports, four solution types checked against the quantified challenge, rejection of a wrong type and seven additional reports. Only propext, Classical.choice and Quot.sound are permitted.

## 2. Dimension-five finite checks

Run the following command from the root with Python 3.12.

~~~sh
python3 -I -B scripts/verify_fiber_bound.py
python3 -I -B -O scripts/verify_458.py
python3 -I -B -O scripts/verify_424.py
~~~

The first command checks the distinct-term condition modulo four, circuit sizes, both omitted-triple cases, an eleven-point positive control and the hyperplane counts. The final two upper bounds should be 474 and 476. The argument that reduces the problem to those checks appears in Section 5.1 of the [paper](paper/main.pdf).

The second command checks two Clebsch cosets (1,920 and 256 pairs), anchored obstructions, point and pair degrees, all 85 normalized seven-hole configurations and positive controls at 11 and 24. Section 5.2 explains the upper bound of 458. The last command tests the 424-point witness over all 1,015,808 ordered progressions with distinct terms.

## 3. Independent external checks

Put cadical and drat-trim on PATH or set the CADICAL and DRAT_TRIM environment variables to their executable paths. Use Python with assertions enabled.

~~~sh
python3 -I -B scripts/test_verdict.py
python3 -I -B scripts/verify_z4_cap128_oracle.py
python3 -I -B -O scripts/verify_85_drat.py
~~~

Expect 61,440 ordered progressions (7,680 sets), the 65,536-subset check, rank five over the binary field, and a verified refutation of 13 compatible half-cubes. The last command checks the dimension-five search with 4, 55 and 26 verified refutations, omitting the four-hole basis shortcut. Temporary proofs are generated and checked on every run. See the [workflow](.github/workflows/verify.yml) for the pinned checker source and digest.

## 4. Current paper and file integrity

~~~sh
sha256sum -c MANIFEST.sha256
mkdir -p build
tectonic -X compile --untrusted --outdir build paper/main.tex
~~~

The current PDF is [paper/main.pdf](paper/main.pdf). Check Theorem 2.1 for the condition $2d\ne0$, then Section 5.1 for the contribution by ahrazzle. Fonts and engine versions can change rebuilt bytes. The timestamp and files under dist apply to the earlier edition. MANIFEST.sha256 covers every tracked file except itself and its detached timestamp. The [historical inventories](dist/README.md) identify their earlier revisions.

## 5. Timestamp and revision

The detached RFC 3161 timestamp binds the current inventory to a time. With OpenSSL available, run the following command offline. The trust roots are taken from the Python environment.

~~~sh
python3 -I -B scripts/stamp_timestamps.py --verify
~~~

This verifies the signature chain and inventory imprint. Check the files against the inventory as well. A timestamp neither verifies a mathematical argument nor determines priority. A maintainer updating the inventory can request a new token with the --mint option. Only the timestamp query including the digest is sent.

The four statements in lean/Challenge.lean are exercise templates. They are never imported by the solution or the library. The replay tests the complete statements with the proof terms in lean/Solution.lean.
