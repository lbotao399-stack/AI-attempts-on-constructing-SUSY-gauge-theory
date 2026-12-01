# Independent full-coordinate review of the one-axis quartic history

Human operator: Li Botao. Independent AI reviewer: ChatGPT GPT-6 Astra Pro,
agent `quartic_full_space_review`. Review date: 2026-11-24 (America/Los_Angeles).
Issue #68; Wilson–Majorana route; bounded C15 calculation.
Reviewed input: `55abb55d3b08115154a567aa79415c8a65211490`,
`n1/research/c15_axis_quartic_20261125/README.md` and replay.
Canonical input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.
First missing review estimate: stationarity of the proposed scalar lift against
every original four-dimensional gauge-link variation, not only profile variations.
No milestone or ledger change is requested by this review.

## Finding

The proposed one-axis lift is stationary in the full quadratic gauge-history
space. The suspected failure from transverse fine modes or connector terms
does not occur. The existing finite replay evaluates all paths but did not
check this stationarity; the accompanying independent replay fills that finite
verification gap. The operator calculation below proves the statement at every
finite depth and every compatible periodic volume.

This review approves the full-space reduction used in Sections 1–3, subject to
the explicitly imported fixed-depth forest coercivity theorem. It does not
constitute a separate review of the positive covariant completion or all C15
acceptance requirements.

## Exact adjoint calculation

Use the source notation for the original linearized 81-path block and its
ordinary counting-measure adjoint. Suppose its outgoing residual has only its
2-link entry nonzero, with value depending only on the coarse longitudinal
coordinate. Pair it with an arbitrary variation of **all** incoming links.

Every connector appears once with the residual at its starting coarse root,
and once with the opposite sign and the residual at the root translated by one
coarse step in direction 2. Those residuals are equal. Hence the complete
connector contribution to this pairing vanishes, including connector links in
every direction.

The remaining straight triple segments contain only 2-links. For a given fine
2-link, the three possible transverse offsets in direction 2 produce total
incidence three after summing neighboring coarse roots. Each of the 81 paths
has weight 1/81. Its longitudinal coordinate belongs to the unique coarse
longitudinal cell. Thus the incoming adjoint has value

\[
 \frac1{27}\,\mu_X
\]

on every fine 2-link in that longitudinal cell and zero on all other fine
links. This is an identity for pairing with unrestricted incoming variations;
no physical variables have been removed.

For the proposed lift, direction 2 has residual

\[
 \mu_X=z_i(X)-z_i(X-1).
\]

The longitudinal pure-gauge adjustment in the source makes all other outgoing
residuals zero. Such adjustments can be chosen backwards through every layer:
the value of the fine gauge function at a root equals the prescribed outgoing
gauge function minus the mean of the three incoming profile values. Extension
constant across each fine longitudinal block suffices. This does not change any
plaquette or any direction-2 residual.

The source interpolation identity is

\[
 z_{i-1}(3X+r)=\frac{(2-r)z_i(X-1)+(r+1)z_i(X)}{27},
 \qquad r=0,1,2.
\]

In particular, including the boundary value from the preceding cell,

\[
 z_{i-1}(3X+r)-z_{i-1}(3X+r-1)
   =\frac{z_i(X)-z_i(X-1)}{27},\qquad r=0,1,2.
\]

At the finest layer, the Wilson quadratic derivative on a 2-link is the
negative of the left side; the next transition derivative is the right side.
They cancel. The Wilson derivative in every other direction vanishes because
the only nonzero curl is independent of the transverse coordinates.

At an intermediate layer, the incoming transition contributes minus its
direction-2 residual; the outgoing transition contributes the next residual
divided by 27. The same displayed identity cancels them. Derivatives in all
other directions vanish separately. The quadratic form is a sum of
nonnegative squares. Therefore this full stationary history is a global
quadratic minimizer. All color directions perpendicular to the chosen Cartan
have zero forcing and the same nonnegative quadratic form.

The fixed finite-volume and finite-depth nested-forest coercivity imported
from PR #53 gives strict positivity on the independent relative coordinates.
The source compactness and analytic implicit-function argument therefore
applies to the true full minimum. Constant Cartan conjugations force the unique
nearby minimizer into the Cartan subgroup, and conjugation reversing its Cartan
generator makes its angle history odd in the terminal amplitude. Consequently
the cubic shift of the minimizer contracts with a zero full quadratic
gradient. Evaluating the quartic functional on the displayed linear lift is
the actual quartic coefficient of the full classical minimum.

## Independent exact finite check

`check_euler.py` directly enumerates every original plaquette and all 81
ordered connector–triple-line–reverse-connector paths per coarse link. It
differentiates their quadratic action with respect to every fine link and
uses `fractions.Fraction` throughout. It does not infer stationarity from the
reduced profile equations. Those equations are used only to supply the
candidate being tested.

Command actually run:

```sh
python3 -I -B review_fullspace/check_euler.py
```

| Coarse periods | Full link derivatives | Plaquettes | Path products | Nonzero derivatives | Quadratic density | Quartic density |
|---|---:|---:|---:|---:|---:|---:|
| (1,2,1,1) | 648 | 972 | 648 | 0 | 108/119 | -2846619/200533921 |
| (1,2,2,1) | 1296 | 1944 | 1296 | 0 | 108/119 | -2846619/200533921 |
| (2,3,2,2) | 7776 | 11664 | 7776 | 0 | 81/128 | -811053/134217728 |

The first two use terminal profile (1,-1); the third uses (1,-1/2,-1/2).
Densities divide by the number of transverse terminal sites, as in the source.
The transverse period-two cases ensure cancellation across distinct coarse
roots is tested; it is not hidden by a one-cell transverse period.

## Scope remaining open

The argument is a classical one-axis Taylor coefficient at each finite depth.
The coefficient formula has the source's explicit depth dependence, but the
analytic neighborhood of the nonlinear minimizer has not been proved uniform
in depth. The result supplies neither the full non-Abelian classical tensor
nor all higher Taylor coefficients, nor actual physical next-output membership.
The frozen C15 acceptance criterion remains open.
