# Verification record

**Date:** 24 November 2026. Base main revision:
`a906e910d2fc2071a1dd763c7529450d75d7cdbc`.

## Exact new computations

| Program | What is independently compared | Result |
|---|---|---|
| `verify_background_locality.py` | A recursive Pfaffian polynomial and formal division versus the differentiated Majorana trace series, retaining both inverse and perturbation derivatives | Twelve exact noncommuting rational cases, degrees five through eight; both contributions are nonzero and each is necessary. Series and scale constants also agree. |
| `verify_all_slabs.py` | Full Wilson Majorana Pfaffians from last-pair elimination versus products of directly constructed Fock operators | Thirteen temporal words at hopping parameters `1/7`, `83/500`, `1/6`; lengths one, two, three and six. The largest Majorana matrix has dimension 72. Fixed orientation signs agree. Smaller cases also check the determinant square. |
| `audit_coherent_transfer.py` | Independent first-pair Pfaffians versus all exterior minors of the non-diagonal spatial block | One, two and three slices pass exactly. A separate four-generator Berezin calculation distinguishes the inverse from its transpose. |

Each program's structured output is committed as a JSON certificate.
`verify.py` executes the programs in isolated Python processes and checks
equality with those certificates. The arithmetic of the new certificates
is rational or Gaussian rational, with symbolic identities for the scalar
series. No decimal residual is used as evidence for these new identities.

The independent transfer replay reuses the primary script's Clifford
matrices and Wilson-matrix assembly. Its Pfaffian elimination, general
exterior-minor construction and explicit Grassmann Gaussian check are
independent. This dependency is stated rather than treating the replay
as independent field assembly.

## Analytic review

The coordinating agent read both complete proofs. A separate audit agent
checked the coherent-state signs, the number of fermion modes, positivity
of the Fock congruence, the exact temporal boundary vector, scalar spectral
Jensen and endpoint continuation. For the determinant estimate, both
reviewed the inverse and varying-average contributions, the rooted sums,
periodic midpoint geometry and physical rescaling hypotheses.

Review found and corrected one overly broad formulation: a bound on a
physical operator perturbation alone does not imply a bound on its mixed
background derivative. The final scale corollary explicitly retains the
local perturbation-family and mixed derivative assumptions. No unsupported
extension to arbitrary small operators is used.

The all-volume statements rest on the analytic arguments and their pinned
inputs. The finite computations test signs, normalization, matrix order and
combinatorics; they cannot establish a continuum limit. This is model-assisted
proof review, with no external human refereeing or proof-assistant formalization
claimed.

## Existing repository calculations

Before adding this directory, all 64 files of the main snapshot were
matched against their Git blob SHA values. The unchanged main entry point
`python -I -B verify.py` then completed successfully: **27 calculations
passed**. That existing suite includes both exact and numerical checks;
the report does not relabel its numerical portions as exact proofs.

Main then advanced to `f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`.
Its thirteen changed or added files were also checked against their
Git blob SHA values. The two newly added executable calculations,
`n1/sector_mass_matching.py` and `n1/supercurrent_channels.py`, both
passed. The earlier twenty-seven calculation programs were unchanged,
so they were not rerun. The new upstream arguments were read for the
status reconciliation; this record does not claim a complete separate
analytic audit of all five new upstream notes.

## Reproduce

From the repository root:

```sh
python -I -B n1/research/continuum_20261124/verify.py
```

The mathematical statements are restricted to finite open temporal slabs
for the Wilson result and the stated gapped/local perturbation hypotheses
for the native determinant result. The interacting critical mass,
nontrivial joint continuum hierarchy, and supersymmetry contact algebra
are not certified by these executions.
