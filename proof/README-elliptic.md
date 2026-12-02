# Rebuilding the exact elliptic certificate

The fifth-order operator is due to Romechenko, [PR 157354](https://github.com/lefttosolve2/open-math-agents/pull/157354), source Git blob `68abbda1050206ad56acd09b23c6fe162e192264`. The independent computation in this directory constructs its rational primitive for the elliptic summand. [The equations and mathematical derivation](elliptic-lean.md) describe the seven identities being checked.

## Environment

Use Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` (mathlib tag v4.33.1). The tested formal-conjectures checkout was `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The Python data generators require Python 3 and python-flint; the tested version was 0.9.0. psutil is used only with the optional memory-reservation flag. The certificate uses Lean's kernel decision procedure.

Start from a clean build directory. Outside the original workspace, run the commands with the indicated Mathlib checkout's `lake env` to provide `LEAN_PATH`, or set that path explicitly. Both build drivers accept `--lean` to select the executable.

~~~sh
python generate_elliptic_lean.py
python generate_elliptic_degrees.py
python run_elliptic_grid.py /absolute/path/to/build --jobs 2
python finish_elliptic_certificate.py /absolute/path/to/build --jobs 2
~~~

## Source and generated files

| Component | Inputs or source to publish | Output |
|---|---|---|
| Operator and primitive tables | `operator.json`, `generate_elliptic_lean.py` | `EllipticData.lean` |
| Degree bounds | `generate_elliptic_degrees.py`, `EllipticExpr.lean`, `EllipticShape.lean`, `EllipticIdentities.lean` | `EllipticAtomDegrees.lean`, `EllipticDegree.lean` |
| Numerical grid | `EllipticGrid.lean`, `generate_elliptic_slice.py`, `run_elliptic_grid.py` | 39 independently checked `EllipticSlice*.lean` modules |
| Interpolation | `PolynomialGrid.lean`, `EllipticRows.lean`, `EllipticLift.lean`, `generate_elliptic_planes.py` | 39 `EllipticPlane*.lean` modules and `EllipticCertificate.lean` |
| Differential identity | `EllipticHornerDeriv.lean`, `EllipticHermite.lean`, `EllipticField.lean`, `EllipticExact.lean`, `finish_elliptic_certificate.py` | Final field-valued fifth-order equation and axiom audit |
| Independently rebuildable mark-3 check | `EllipticSpecialization.lean`, `EllipticExactThree.lean` | The same differential identity with mark 3 and arbitrary $u,z$ |

The three generated source files in the research directory can be shipped for inspection or regenerated from the first two commands. The 78 per-grid modules and all compiled objects can be omitted from a source publication. The drivers generate the full set of modules in the selected directory. Use one build directory and identical `--batch` values in both commands. A batch of four is the default. Each worker needs about 2–2.5 GiB in the measured run. The full box has 77,532 integer points; each checks seven equalities. Individual slices in the measured two-to-four-worker runs generally took 2–3 minutes. The grid driver can reuse completed slices after interruption. A fresh build directory is required if the table, Lean toolchain, or checker source changes.

## Audited declarations

The final build prints axiom dependencies for the following declarations.

- `Elizalde.EllipticIdentities.elliptic_certificate` gives all seven polynomial identities in any characteristic-zero integral domain.
- `Elizalde.EllipticIdentities.polynomial_certificate` specializes them to three independent variables in $ \mathbb Z[u,s,z]$.
- `Elizalde.EllipticField.candidate_exact` applies the original fifth-order operator to the actual elliptic form and identifies the result with the derivative of the degree-23 primitive. It states ordinary coordinate, curve and nonvanishing hypotheses and has no remaining grid or recurrence assumptions.

The univariate root argument and the compressed Horner shape proofs are checked generically. Python computes the supplied coefficients; the Lean slice proofs compare the specialized data and residuals using `decide +kernel`, and the lifting proofs turn those finite comparisons into universal identities. No external arithmetic evaluation is admitted as a Lean axiom.
