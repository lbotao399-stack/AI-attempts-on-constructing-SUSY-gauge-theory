# Independent review of curved coherent history precision

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, delegated scope-review agent.
This is a separately attributed AI mathematical review, not an external
or human referee report. The proof author is the background/locality
agent. Task [Issue 96](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/96),
scientific input `22fc7463f74da9aeb68d1882bbc27232365b4a8d`, tree
`e8a8545bd20b04b725e2041ca9bc21eda8d198a9`.

## Verdict and reviewed files

**Pass at the stated coherent-reference scope.** The proof supplies an
exact relative compact decomposition on every real terminal background,
then physical centered positive cuts on its explicit small-curvature
domain. All normalized kernels, actual intermediate variables, unequal
coupling weights, physical affine factors, original atom supports and
matrix coordinates remain.

I read [curved_relative_precision.md](../curved_relative_precision.md),
the [complete coefficient companion](../physical_coefficient_energy.md),
and the entire finite verifier. I checked the dependencies against the
immutable positive-reference, averaged filling, finite localization,
relative-centering and PR95 flat-history sources. The independently
reviewed identities are recorded below.

| Reviewed file | SHA256 |
|---|---|
| `curved_relative_precision.md` | `e4814c9ee96798fd0fb5236adb102c863b0cd46cea71cbe30a4cc13e759ef313` |
| `physical_coefficient_energy.md` | `d2d019085bf5ad0ed332c0a0ede9cbd3150d1b03b6757d24699a4194194037f6` |
| `verify_curved_history.py` | `fbd571eaca0dd9cd6a6ecec069c98d97e5906b205883f6eae87deec67b8fd174` |
| `curved_history_certificate.json` | `975dbc734dd6cfbe975ba7e8a8d03784c3ba9f2d5acc533c9f76b9fb66e98b14` |

The relative comparison is centered at the coherent staircase. Its
physical force need not vanish there. The separately proved local
stationary map is reviewed in
[stationary_map_review.md](stationary_map_review.md); it does not silently
move these positive cuts to that displaced center.

## The noncommuting nine-face comparison

The actual ordered product uses transverse rows `0,1,2` and, within each
row, horizontal positions `2,1,0`. Each face has its transverse-first,
then horizontal connector. Adjacent inverse cancellation gives the full
side-three boundary without interchanging matrix factors.

For a coherent staircase, eight reference faces in that tile are
identity. The upper-right face is the complete coarse reference
plaquette. Its actual connector is not generally its reference
connector. The actual transverse-first connector differs from the
increasing-coordinate forest path by a complete internal two-by-two
rectangle. The four internal reference plaquettes are identity, so
the original unitary filling bounds its distance from identity by
the sum of those four actual relative plaquette distances.

The retained coarse-reference commutator costs

\[
\|P E_{i+1,p}P^{-1}-E_{i+1,p}\|
\le2\|E_{i+1,p}-1\|\,\|P-1\|.
\]

Therefore four faces carry coefficient `1+2delta_p` and the other five
carry coefficient one. Squared Cauchy--Schwarz gives

\[
4(1+2\delta_p)^2+5\le4\cdot25+5=105,
\qquad0\le\delta_p\le2.
\]

This verifies (6)--(8), including the extra curved connector term. The
same reasoning includes a period-one terminal torus: the upper-right
reference face then retains its full coarse commutator. It is not
replaced by identity.

The residual and averaged-path fillings cross at most one current-cell
boundary, so their reference plaquettes are identity. Their existing
full normalized-kernel inequality and filling column `1134` therefore
remain valid with the relative distances. The complete four-edge
plaquette comparison and six edge incidences give

\[
4\frac{105}{2}+96\cdot28=2898.
\]

## Exact positive atoms, allocation, and common zero

Expanding the substituted five-line identity from PR95 cancels the thin
plaquette, path-difference and link-mismatch terms exactly. Its four
bracket coefficients remain `2`, `4`, `96`, and `384/81`. The remaining
fine-plaquette coefficient is

\[
5796-420\,\operatorname{tile\ multiplicity}
 -\frac{384}{81}\operatorname{filling\ column}\ge0,
\]

because the respective multiplicities are at most `1` and `1134`, and

\[
420+\frac{384}{81}\,1134=5796.
\]

This last equality is the worst-case budget, not an assertion that every
actual remaining coefficient equals zero. Each complete bracket is
nonnegative and individually zero at the coherent curved history.

The hierarchy has ratio `5796=2*2898`. Exact telescoping retains the
kernel coefficient

\[
1-\frac12-\frac{96}{5796}=\frac{467}{966}>0
\]

and the relative-link reserves in (14). Every intermediate parent link
in those reserves remains an integrated variable.

The actual boundary-parent ancestry telescopes as a matrix difference
to the fixed terminal staircase. A chain has at most `k` terms, and
one relative link belongs to at most `k*27^(k-1)` such chains. The
individual nonnegative chain brackets and their exact leftover
coefficients give

\[
2h_L^{\rm rel}\sum_{i,e}\|U_{i,e}-E_i{}_e\|^2,
\qquad
h_L^{\rm rel}
=\frac{\gamma}{6816k^2(5796\cdot27)^{k-1}}.
\]

Thus `156492=5796*27` and `9842304=6816*1444` give precisely (15).
The extraction uses individual positive atoms; arbitrary-cut stability
is not inferred merely from a global summed coercivity inequality.

## Physical compensation and unequal widths

The dimensionless action is the actual physical exponent multiplied by
`g_max^2`. Every weight `g_max^2/g_i^2 >= 1` leaves its positive surplus
in the decomposition, and all factors in the original normalized kernel
identity remain in the density.

The physical-relative error is only in the starting scalar reference.
Its exact coherent value and its full homogeneous fine-linear force
remain as the physical factor (17), divided by the original `g_0^2`.
The coherent value is generally a function of the terminal field.
No stationary cancellation or physical normalized rough estimate is
inferred from subtracting these terms in the auxiliary centered action.

For the complete direct finite list, the real error row is exactly bounded
by `(g_max^2/g_0^2) C_fin delta`. Each signed centered word receives its
proved quadratic majorant, while the opposite quadratic is subtracted
from half of the on-site reserve. On the whole principal domain,

\[
\|1-e^{iv^a\sigma_a/2}\|^2\ge\frac{|v|^2}{\pi^2},
\qquad |v|\le2\pi.
\]

The domain (20) therefore leaves the nonnegative on-site coefficient
`h_rel,L`. Its Hessian is `h_rel,L/2`, since the chord squared has
quadratic coefficient `|v|^2/4`. Each compensated atom has zero value
and gradient at the coherent history.

The original starting-width ratio remains in (20), and the upper bound
retains `g_max^2/g_min^2`. There is no uniform assertion over unbounded
width ratios. Finite collars require the actual finite localization and
all complete compensation supports. The infinite tail remains exact;
the global uncut statement follows from its absolute word convergence.

The coefficient companion makes the separate whole-coarse-series estimate.
Its one-insertion quartic improvement is necessary:

\[
6\left(4\frac{4^2}{8}+\frac{8^2}{4}\right)=144.
\]

I identified the earlier mismatch between a generic two-insertion
definition and this sharper count. The final text halves the remainder,
constant and linear estimates consistently for the one-insertion word.
Its geometric root count also precedes restriction to actual integration
links and the `8L^4` conversion. A restricted energy row alone would not
control all roots of a filled geometric support. The final ordinary and
square-root moments retain these full supports, the added coarse factors,
and the explicit half-decay reserve. The separate coefficient review
checks those complete bounds in detail.

## Curved upper bound, ranks, and Gaussian forests

The upper estimate `24(c+M^2)` was contributed by this reviewer during
the proof discussion. The coordinating agent independently checked it
against the original trace normalization; it is not presented here as
an independently reviewed contribution of the same reviewer.

At the common zero, every relative curvature vanishes, so derivatives
of connecting transports multiply zero. With the source norm
`Tr(f^2)/4`, one plaquette satisfies

\[
\|f'_p\|_2^2
=\frac12\left|\sum_{\partial p}\text{transported }v_e\right|^2
\le2\sum_{\partial p}|v_e|^2.
\]

The Hessian factor two, six incidences, and the transported convolution
norm bounded by `M` give (23). Omitted relative positive tail atoms
have positive Hessians at their common zero. The relative quartic
has zero Hessian.

Independently checking the remaining author calculation, the centered
physical error changes the Hessian by at most `2 C_fin delta` before
its starting coupling weight. Each actual normalized kernel contributes
at most `2||A_(i+1)||^2+(2/9)||A_i||^2`, including all three coordinates.
The terminal variation is zero, so the full history upper coefficient
is `20/9`. These facts give exactly (24). Its physical lower bound is
`h_rel,L/(2g_max^2)`.

The removed positive Hessian sum has rank at most

\[
\frac{732(81^k-1)}{80}|J|,
\]

where `J` covers the original deleted atom footprints in terminal cells.
The count retains all real nonforest coordinates at every history level.
Later covariance or source attachments do not alter that matrix rank.

Grouping overlapping original footprints first makes the removed
positive sum block diagonal on the actual disjoint forest blocks. The
choice `p=1+h_rel,L/(4B_L^curved)` gives

\[
H-pV\ge\frac{h_L^{\rm rel}}4 I,
\qquad
C_T^{-1}-pV\ge\frac{h_L^{\rm rel}}4 I,
\]

by the same positive block-multiplication comparison as in the source.
Its finite-rank determinant cost is

\[
\left(\frac{4B_L^{\rm curved}}{h_L^{\rm rel}}\right)^{
\operatorname{rank}V/2}.
\]

The physical Gaussian scale is `g_max`. Neither an exterior-volume
factor nor a later source-support factor is inserted into this rank cost.

## Independent exact replay

I inspected the full verifier, including its Pauli-quaternion product
sign, formal word cancellation, original forest paths, periodic edge
occurrences, and coarse-argument support construction. I then executed
it with `python3 -I -B` using `runpy`, intercepting its certificate write
in memory. The generated bytes matched the existing certificate exactly.
All four authored files retained their before-replay SHA256 values.
The replay exited successfully; elapsed time was 1.809 seconds.

The complete four-dimensional coherent cases were
`(k, terminal period)=(1,1),(1,2),(2,1)`. They have nonidentity terminal
plaquettes; the checks are not confined to a flat reference.

| Finite check | Exact count |
|---|---:|
| Full fine reference plaquettes | 48,114 |
| Complete coherent 81-path identities | 32,076 |
| Edge occurrences in those complete paths | 352,836 |
| Formal nine-face identities | 594 |
| Formal four-face connector identities | 594 |
| Rational relative-tile, commutator, coarse-edge and coherent-zero checks | 594 of each |
| Complete pair-word support checks | 5,184 |
| Winding cases among those pair words | 2,880 |
| One-insertion local support cases | 36 |
| Exact history allocations | 20 |
| Exact nonnegative ancestry coefficients | 210 |

These checks exercise actual noncommuting matrices, full periodic fields,
the original normalized-kernel path family, and complete supports. They
do not numerically certify all volumes, all coarse Taylor coefficients,
a stationary fixed point, or physical source normalization. The uniform
statements follow from the written analytic inequalities and their review.

## Packet integration and unchanged gates

The packet README's corrected precision factors are consistent:
the coherent physical cuts have gap `h_rel,L/(2g_max^2)`; the separately
proved full local stationary Hessian has gap `h_rel,L/(4g_max^2)`.
Its actual stationary-history intrinsic-covariance application is reviewed
separately. The README now correctly labels the plaquette cancellation
as a worst-case budget and the kernel-anchor count as an upper count.

PR94's separate one-step stationary-energy work has its own declared
scope. This grouped coherent proof does not import its global stationary
conclusions or alter its files. A local grouped stationary solution also
does not establish global compact minimality or positive cuts after its
full multiplicative displacement.

The unchanged B08 criterion still requires the actual interacting
gauge-invariant mass condition and bare critical trajectory in the
needed locality and source domain. C14 still requires the complete
physical normalized source/composite estimate on that critical domain.
C15 still requires the same actual step and every generated parameter,
interaction envelope, source weight, and next radius. The present
reference theorems do not close those gates. Wilson remains **40**;
this packet earns **zero additional points**.
