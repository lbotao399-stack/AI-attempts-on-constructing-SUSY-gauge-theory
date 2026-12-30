# Independent review: analytic cell heat lift and complete-source compensator

Human operator: Li Botao. Reviewer: OpenAI ChatGPT GPT-6 Astra Pro,
`/root/acceptance_audit`. Reviewed on 5 December 2026, Asia/Shanghai.
This is a distinct internal AI mathematical and scope review, not external
human refereeing or formal kernel verification. The reviewer independently
read the proof and checker and executed the frozen exact replay.

## Bound artifacts and decision

| Artifact | SHA-256 |
|---|---|
| `analytic_heat_lift_complete_sources.md` | `85039f46ea21a878182f2fdf2a6cf26d758e13ba1ed78c7fbd019982eefa2388` |
| `verify_analytic_heat_lift.py` | `49514deeaa3290c94db26f0fb03c5599c06243657041097a7e5de986ff1670be` |
| Imported `verify_cell_low_modes.py` | `4f5d1c0306a03db4179a3717a311bdad793b49153078d99ad2c81611ed919789` |
| `cell_low_modes_sources.json` | `7b6597f0a28731ff091d6baa7012408d4818b7b48434ef141af54870c71bae7c` |
| `analytic_heat_lift_independent_replay.json` | `d45f96c4b21c776b41dcb2005a2ca011a862ffe8898600f66b4f055d47c9168c` |

**Accepted at the stated finite-volume analytic and complete-source scope.**
The cell heat reference has an inverse bound `64b^2` for every original
real compact field. Its exact compensator preserves every original
coefficient and has an absolute source price bounded by `exp(28V_b)`.
A common complex chart has reference inverse bounded by `128b^2` and
compensator price `exp(64V_b)`. The reference is analytic on a fixed fine
space; no sharp spectral projection or choice of eigenvector chart is
part of its definition. The original signed physical normalization and
the running critical mass remain uncontrolled. No score change follows.

## Original source identity and antecedents

The companion low-mode proof reviewed here has SHA-256
`8dd7a2dfa08dcc28e1cabba48336e99a9e038ac4f1255fa65e656ba18aec8914`.
The seven source blobs in `cell_low_modes_sources.json` were independently
fetched and inspected during that review, and independently rehashed in
this replay. They pin the native paths and exact blocking, the original
Wilson gap conventions, the earlier Dirichlet defect and local-overlap
work, and November QCD's `YM.QCD.Grass.push` at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`.

That November declaration supplies the complete-Dirac-source integration
architecture, not an assumed Majorana identity. The present proof uses
the original charge form and proves its finite Majorana estimates
separately. Neither this review nor the checker claims a Lean build.

The heat term is added only to a reference and subtracted exactly by
the finite Grassmann exponential. Equation (8) is an identity on the
original fixed fine space before any gauge integration. It preserves
the original native coisometry, scalar contact, thermal seam, physical
dilation and hard-product gauge history. The original bare coarse
Gaussian and scalar `c_b^(6V_b)` remain outside the fine contractions;
all twelve coarse coordinates per cell and all generated contacts stay
in the complete polynomial. No replacement gauge law is introduced.

## Real reference, trace and the full paired-source bound

For every nonnegative eigenvalue of the Neumann comparison matrix, the
displayed scalar minimization gives the lower bound `3/(64b^2)` for
`H/2+B`. Subtracting the allowed mass magnitude `1/(32b^2)` leaves the
gap `1/(64b^2)`. The comparison drops only nonnegative crossing terms,
while the physical operator retains all of them. The same inverse bound
holds for the adjoint. The repository's original mass cap is intersected
with this interval when that narrower cap is required.

The heat term is real symmetric, gauge covariant and spin independent,
so it preserves charge transposition and gamma-five Hermiticity.
Accretive interpolation to the identity proves positivity of the
charge-normalized reference Pfaffian in the original orientation.
This argument concerns the reference only; the compensator retains
every original zero and sign.

The heat comparison at time `16b^2` counts all three adjoint colors
and all four spins. Its trace bound is

`Tr(B) <= 3 V_b (1-e^-64)^-4/(4b^2) < 7 V_b/(8b^2)`.

Each color eigenvalue produces two skew pairs in the compensator, while
it occurs four times in the full trace. Hence the exact paired product
is bounded by `exp[(M/2) Tr(B)]` for covariance norm `M`, with no missing
factor of two or spin multiplicity.

The source estimate uses the full exterior volume of the original row
matrix. Orthonormalizing independent original rows extracts exactly
`sqrt(det(R R^dagger))`; dependent rows give zero. Appending the
compensator's unit rows gives exterior volume at most one by the Gram
determinant bound. Compressing the skew covariance to this row span
bounds its Pfaffian by the covariance norm to half the number of rows.
More rows than fine dimension give zero by exterior degree. This proves
the termwise bound for every source degree, including saturation when
the original scalar Pfaffian vanishes.

With `M=64b^2`, the resulting exponent is exactly
`24(1-e^-64)^-4 V_b<28V_b`. No division by the original Pfaffian is used.
The diagonalization serves only to bound a finite algebraic expansion;
its frame need not vary continuously with the links.

## Common complex chart and trace-norm bound

The continuation uses inverse-word transposes for reverse links and the
native sharp map. It does not introduce complex conjugation into a
holomorphic operator. The original path estimate yields
`||L_b(z)-L_b(0)||<=96rho`; the internal comparison stencil gives
`||H(z)-H(0)||<=32rho` by its degree-eight row and column bounds.
The reverse-transport convention keeps the continued color matrix
symmetric, so `C B(z)` remains skew.

For `rho=1/(65536b^2)`, Duhamel's formula gives
`||B(z)-B(0)||<=32rho e^(1/128)<64rho`. The reference perturbation
product is therefore at most `5/32`. The inverse bound is
`(2048/27)b^2<128b^2`, uniformly over all real compact centers.
The reference Pfaffian remains nonzero on this common chart.

The trace-norm comparison in (15) is valid without commutativity.
For each finite product, Schatten Holder bounds the trace norm of the
product of `n` identical factors by their Schatten-`n` norm product.
The ideal inequality separates the positive heat factor from the
operator-norm perturbation factor. Taking the finite-dimensional Lie
product limit yields

`||exp[-t(H+E)]||_1 <= exp(t||E||) Tr(exp[-tH])`.

Applied here, this gives `||B(z)||_1<=e^(1/128) Tr(B(0))`. Unitary
skew singular-pair factorization has total pair weight
`||C B(z)||_1/2=||B(z)||_1/2`, because the original charge matrix is
unitary. It expands the same finite compensator, without changing the
physical normalization. With complex inverse price `128b^2`, its
exponent is bounded by

`48(1-e^-64)^-4 e^(1/128) V_b < (7168/127)V_b <64V_b`.

Only the magnitude of the complex reference Pfaffian is used. The
dagger in the pointwise Gram volume measures an absolute norm and
does not alter the holomorphic definition of a source coefficient.

## Actual replay and acceptance boundary

The reviewer executed:

```sh
python3 -I -B verify_analytic_heat_lift.py --source-root /workspace/scratch/12455162c24c/rg-work/source_cache --json
```

The final receipt reports 119 counted exact assertions, separately
recording 252 enumerated compensator terms and 132 terms that vanish
by full exterior degree. It checks 24 complete compensator identities
and their rational absolute envelopes, four dependent-row controls,
the original charge-preserving full-spin rotation, and all seven source
blobs. The fixtures include four nonzero saturated readings at a
singular physical block, one negative original scalar Pfaffian and five
nonzero complex readings. Fifteen cases differ if the compensator is
discarded. These tests use rational and Gaussian-rational arithmetic.

The algebraic finite fixtures do not evaluate an actual gauge-field
heat exponential or a physical Haar integral. Their absolute envelopes
use rational upper bounds for complex pair magnitudes. The all-field
heat, gap, trace and complex-chart claims follow from the mathematical
arguments, not from the finite tests. No unperformed numerical spectral
test or all-scale iteration is represented as verification.

The fixed-space analytic reference removes the sharp projection's rank
discontinuity from this integration identity. It does not establish
closure of a connected-interaction recursion, of physically rescaled
source norms or of the critical trajectory. Applying the coefficient
bound under the original gauge integration bounds an absolute numerator
by the positive reference weight; it supplies no lower bound for the
original signed denominator. The price remains exponential in actual
coarse volume and is not a volume-independent partition comparison.

The canonical score remains `1012/25=40.48`. The open B08 and C14--C18
acceptance requirements remain open; none is replaced by a weaker
reference-theory condition.
