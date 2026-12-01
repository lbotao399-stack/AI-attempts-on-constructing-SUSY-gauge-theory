# Final distinct review of the complete magnetic thermal envelope

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author under review: ChatGPT, GPT-6 Astra Pro, `/root`.
Distinct reviewer: ChatGPT, GPT-6 Astra Pro, `/root/negative_endpoint`.
Issue 149, cliff40-15, original Wilson–Majorana B08.3.
Input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.

**Decision: accept the stated bounded scientific claims. No original
endpoint, admissibility, trajectory, or critical-source gate is closed;
completion credit remains zero.**

## Final files actually read

| File | Bytes | SHA-256 |
|---|---:|---|
| `complete_magnetic_thermal_envelope.md` | 10865 | `b36296740a9bfcf9d79c6ee5d0605609a73f1495d0aa242b603afb49b3788fbd` |
| `verify_magnetic_thermal_envelope.py` | 9915 | `a2541dd0c97e420c9aadc425fd3ce8cc9a945426e818c9cba0899744bf266980` |
| `magnetic_thermal_envelope_receipt.json` | 3243 | `3fc0f8bc166dc70bd7fc2986072ab696fbdd861e44e3c429dceba29adb65ac12` |

All three files were read in full. Their bytes were checked before
and after the replay and were unchanged. The full analytic review
is in `thermal_envelope.md`; this final review binds the actual
author implementation to that decision.

## Independent executable replay

Executed the final primary program with Python 3.12.14 and SymPy 1.14.0:

```sh
python3 -I -B verify_magnetic_thermal_envelope.py
```

The actual invocation used the absolute path to the program in the
new research packet; its complete argument list is recorded in the
JSON review. Exit status was zero, standard error was empty, and
standard output matched the saved receipt **byte for byte**. Its
SHA-256 is the receipt hash displayed above. Both declared primary
groups passed. This independent replay adds no primary groups and
no completion credit.

The script's two groups accurately describe what it executes:

1. Exact rational symbolic identities for the concave integrand,
   positive tangent intercept, inverse representation, rational
   tangent derivatives, and the finite geometric-sum identity.
2. Complete finite rational thermal algebra fixtures, supporting
   lines, tensor products of independent histories, centered product
   differences, two negative controls, and abstract scalar sharpness.

## Scientific proof and normalization

The positive integral in the author note has the correct factor
`sin(pi/t)/(2pi)`. Its rational integrand has second derivative

\[
-\frac{2z(z+1)^2}{[z+a(z^2+z+1)]^3}<0.
\]

This proves strict concavity, while the author endpoint limits
justify Jensen on the closed interval. The whole physical
coherent pair weight has the original divisor `N^3 Z_N`, both
thermal orientations, and the centered-difference factor `1/2`.
The inherited complete source theorem is pinned at Git blob
`dc04d453e8816a3b6be58b3c822d54a7319eec12`.

Equal-gap weights remain in the canonical moment with selfcurrent
factor one and derivative factor zero. Possible zero-transfer
pairs remain with their full canonical weight and zero propagated
factors for `t>1`. The proof does not invert the transfer or remove
a state sector. Every state and its common momentum remains in
the full physical trace.

The nonlinear replacement of the exact equal-time moment `Q` by
`24/(1+m)` has the correct inequality direction. The tangent
intercept is strictly positive even when its slope is negative,
so the same replacement in the rational supporting-line bound
is valid. The final note preserves the actual magnetic
selfcorrelation and does not identify it with the full current
or a source-free Haar norm.

The ordinary two-history extension has exactly `Q^2`, `b(t)^2`,
partition `Z_N^2`, spatial divisor `N^6`, and sixteen outputs.
There is no extra factor of two. Its product difference is

\[
-\partial_0^c[b(t)^2]
=[-\partial_0^c b(t)]\,[b(t-1)+b(t+1)].
\]

All four products of thermal orientations and the two histories'
separate common momenta remain. The author correctly excludes
a claim of sharpness in the narrower factorized product-source
class and assigns no sign to the original gamma-zero products.

The additional numerical constant `31/[5(1+m)t]` is supplied by
`complete_paired_magnetic_bound.md` and its distinct review. This
review validates the concave envelope and its normalization; it
does not replace that other component's mathematical review.

## Fixture scope and counting audit

Each finite fixture has seven state labels, with five in one
declared momentum and two in another. Every permitted ordered
row is retained, so the exact count is `5^2+2^2=29`. Each source
column is explicitly generated with four nonzero output entries
before its squared norm is formed. The full tensor fixture has
`29^2=841` ordered rows, and multiplication of the two complete
four-output squares is exactly the sum of all sixteen output
products. No momentum equality is imposed between the histories.

The fixtures contain distinct equal-eigenvalue state labels and
zero-transfer labels. Their positive canonical weights are
explicitly checked, and their folded and original ordered sums
agree exactly. Both positive and negative supporting-line slopes
are present. The two negative controls reject a false centered
product rule and omission of a positive tangent intercept.

The finite fixture spectra and source columns are algebraic test
data. The script explicitly says they are **not physical Majorana
models**. Its stated four-output and sixteen-output counts concern
the complete algebra fixtures, not a computed physical lattice
state count. The metadata does not inflate finite arithmetic
checks into physical integral evaluations or analytic uniformity.

## Accepted and excluded conclusions

Accepted: a new all-cutoff upper bound for the actual complete
magnetic derivative at its actual selfcorrelation scale, exact
rational supporting-line certificates, and the complete ordinary
independent-two-history extension.

Unproved: actual numerator signs, positive electric-row margin,
successful determinant exclusion, admissible critical or residual
masses, compatible interacting trajectory, and critical-source
identification. No physical transfer spectrum or interacting
Haar integral was evaluated in this replay. The analytic theorem
supplies its own uniformity; the finite fixtures do not supply it.

This is a distinctly attributed internal AI review. No external
human refereeing or formal proof-assistant certification is claimed.
