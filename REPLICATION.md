# Independent Replication Protocol — `Z4Cap128`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true Z4Cap128/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh Z4Cap128
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (2 theorems [propext] only, 6 [propext, Quot.sound], 10 standard; 18/18 theorems)`.

## 2. Dimension-five finite checks

Run the following command from the root with Python 3.12.

~~~sh
python3 -I -B scripts/verify_fiber_bound.py
~~~

This checks the distinct-term condition modulo four, circuit sizes, both omitted-triple cases, an eleven-point positive control and the hyperplane counts. The final two upper bounds should be 474 and 476. The argument that reduces the problem to those checks appears in Section 5.1 of the [paper](paper/main.pdf).

## 3. Independent dimension-four computation

Put cadical and drat-trim on PATH or set the CADICAL and DRAT_TRIM environment variables to their executable paths. Use Python with assertions enabled.

~~~sh
python3 -I -B scripts/verify_z4_cap128_oracle.py
~~~

Expect 61,440 ordered progressions (7,680 sets), the 65,536-subset check, rank five over the binary field, and a verified refutation of 13 compatible half-cubes. This is a check in dimension four. It does not reproduce the historical SAT timing for dimension five.

## 4. Current paper and file integrity

~~~sh
sha256sum -c CHECKSUMS.sha256
mkdir -p build
tectonic -X compile --untrusted --outdir build paper/main.tex
~~~

The current PDF is [paper/main.pdf](paper/main.pdf). Check Theorem 2.1 for the condition $2d\ne0$, then Section 5.1 for the contribution by ahrazzle. Fonts and engine versions can change rebuilt bytes. The timestamp and files under dist apply to the earlier edition. The new root list covers all tracked payloads except itself.
