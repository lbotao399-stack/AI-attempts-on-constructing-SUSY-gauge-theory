# Internal AI review: relative axial gauge and the larger conditional box

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`;
milestones C14/C18. Human operator: Li Botao. Reviewer:
ChatGPT GPT-6 Astra Pro `/root/overlap_positivity`.
Date: 5 December 2026 (Asia/Shanghai).

This is a separately attributed internal AI analytic review and exact
replay. It is not external human refereeing or formal verification.

## Decision and exact inputs

**Accept the conditional theorem at its stated scope. No milestone closes.**
The new argument proves the boundary-fixed squared-link estimate with
constant 70, its marked-resolvent application, and the original complete
terminal-source comparison on qualifying exterior fibers with
`L^6 log(beta) = o(beta)`. The unresolved exterior hypothesis is retained.

The following SHA-256 digests identify the reviewed bytes:

| File | SHA-256 |
|---|---|
| `relative_axial_box_source_bound.md` | `12b019357d76e9e79b298d53c6f67407f1eaccfbb97ad544d8a88e5a9b250e71` |
| `check_relative_axial_box.py` | `721dce16b54cd0e654da28b8db024b68867c8c6732786095bfd3c00e8f0d2ba9` |
| `relative_axial_box_reviewer_receipt.json` | `73c22511dc17010f1299b9a5b6379b5c44853502552197cdb0762ee2994f2af0` |
| `charged_fillings_vacuum_units.md` | `8b1b35804deb3424f025cda2a6b8568f9ee4432536a86d98eb597ae67e51e439` |
| `massless_box_source_normalization.md` | `a273f883549292e30b06a2b47b1ecb71545834ece72c4027f7d56615cfc2fe32` |

The two existing comparison files are inherited inputs from main
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.
I read those inputs, the new proof and the exact replay implementation.

## 1. Boundary geometry and the constant 70

I independently reconstructed the argument before reading its final
constant calculation. The order of the column holonomy discrepancy in
equation (5) is essential and correct. Equality of the original top
boundary links gives that equation without commutativity assumptions.
Subtracting the common bottom link on its two sides expresses the
covariant difference in equation (6) as the sum of the two top-strip
errors, up to unitary left and right factors. Each squared top-strip
error is at most `2 L E_box(U)`. The inequality for the square of a
two-term sum therefore gives exactly `4 L` times the sum of the two
box energies. There is no missing multiplicity of transverse columns.

The bottom links may be nonidentity and curved. The scalar distance of
the holonomy discrepancy from the identity changes by at most its
covariant neighboring difference. One-dimensional telescoping to a
side boundary gives the stated summed bound; the same argument along
one path gives the maximum chord `2 L sqrt(E_box(V)+E_box(U_0))`.
The stated energy condition makes this at most one half.

The logarithm estimate is valid for noncommuting matrices: applying
the telescoping difference formula to each term of the logarithm
power series gives the convergent Lipschitz bound two. The principal
logarithms are anti-Hermitian, so Duhamel's integral has unitary
surrounding factors. Conjugation covariance of the logarithm follows
from the same power series.

Substitution in equation (9) gives the identity at the bottom, the top
and every side-boundary vertex. Extending this gauge by the identity
outside the box is therefore legitimate. The longitudinal sum is
bounded by `16 L^2` times the total energy. For transverse links there
are at most `L` interior heights; the two strip sums contribute
`2 L^2` times the total energy, and the correction sum contributes
`16 L^2` times that energy. The three-term square estimate gives
`3(2+16)=54`, hence `16+54=70`. Boundary transverse links contribute
zero. The separate `L=1` case is immediate because all links lie on
the boundary.

This calculation uses the gauge solely for a spectral comparison.
It does not change the conditional integration domain. In particular,
moving an interior link that was originally frozen causes no problem:
the marked hypothesis is imposed on every closed-box edge, and the
gauge leaves all exterior links unchanged.

## 2. The marked-resolvent improvement

The new estimate retains the original reference inverse on the left
of the two-endpoint Wilson resolvent identity. In each input site
column, the changed Wilson stencil has at most eight nearest-neighbor
blocks. The squared Hilbert--Schmidt norm of their sum is at most
eight times the sum of their squared norms. The reference marked
bound applies separately to the neighboring endpoint blocks, and
the adjoint link difference is at most twice the fundamental chord.
Summing input columns counts each physical changed edge only a fixed
number of times. Multiplication on the right by the outgoing Wilson
resolvent and integration over the fixed contour preserve the stated
uniform constant.

I separately checked the final explicit constants. The circle
`|z-7|=13/2` encloses the entire positive Wilson band and has distance
at least `1/sqrt(2)-1/2` from both admitted bands. Its resolvent bound
is therefore `2(1+sqrt(2))`. Incoming-hop counting, the squared
adjoint-chord bound and the two orientations of each edge give
`8*4*2=64` before taking the square root. Contour integration then
gives exactly `8*2(1+sqrt(2))*13/2=104(1+sqrt(2))`.

Thus equation (12) holds in Hilbert--Schmidt norm and consequently in
operator norm. It does not assume that the outgoing physical overlap
operator is invertible. The termwise trace bound is still available
by the original finite-rank argument. The improvement is the retention
of the sum of squared link changes instead of replacing every change
by its maximum before summation.

## 3. Source normalization and the width exponent

For low-energy fillings the sum of the reference and outgoing energies
is at most `5 c_A/(4 L^2)`. Consequently the boundary-fixed estimate
gives the number `175 c_A/2` inside the squared-link bound in equation
(14). Choosing the fixed `c_A` small enough gives the required
relative operator norm at most one half and hence inverse norm at
most `2 A N` on the original outgoing field.

For the explicit threshold in equation (13a), the arithmetic is
`350*104^2=3785600` and `(1+sqrt(2))^2=3+2sqrt(2)`.
Squaring equation (14) consequently bounds its right side by
`(175/2)/350=1/4`. The other threshold `1/115200` makes each
affected reference plaquette chord at most `1/480`. At
`beta>=1920^2`, four changed link chords add at most `1/480`,
placing the whole denominator ball inside the closed plaquette
chord ball of radius `1/240`. Splitting each plaquette by its
principal square root puts both convolution arguments strictly
inside the positive single-bump support. Continuity on that
compact plaquette ball gives the required positive minimum.

All original averaging paths and their source contacts remain in
equation (15). Only the finite rank and norm are used to bound their
determinant perturbation. The sharpened constant in the final text is
valid because, exactly,

\[
 c_b(1+2ANt)=c_b+2AN/b=c_b+64A\le\frac{1+128A}{2}.
\]

For the high-energy fillings the reference remains fixed; no inverse
of the outgoing physical matrix is used. Hence all outgoing exact
zero modes and their source-saturation coefficients are included.
Every varying plaquette lies in the closed box because every boundary
edge is fixed. The relative action gain is therefore
`3 c_A/(4 L^2)` with no omitted exterior plaquette term.

The denominator is restricted to ordinary raw-link balls, as in the
existing proof. Their entropy cost is `C L^4(1+log(beta))`; the small
energy of the reference puts every affected plaquette in a fixed
positive interior collar. The Wilson cross term is retained in
equation (16). Dividing the entropy term by `beta/L^2` gives
`L^6 log(beta)/beta`. Dividing the cross term by the same scale gives
at most `C_A L^3/sqrt(beta)`. Both tend to zero under equation (1).
The lower-ball inverse perturbation also tends to zero. This proves
equation (17) for all sufficiently large cutoffs on the specified
class of exteriors.

The constants can depend on the fixed reference bounds and fixed
terminal resolution, and do not depend on the varying cutoff, box
width or exterior within the hypothesis class. Unaffected zero gauge
weights give the stated raw zero-equals-zero case. The complete
terminal-algebra conclusion follows from the already recorded
top-word domination, including bounded fine-gauge spectators.

## 4. Exact replay actually performed

I ran:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_relative_axial_box.py --output n1/research/overlap_adjoint_20261205/relative_axial_box_reviewer_receipt.json
```

The final four fixtures passed: flat references at `L=2,3,4` and a
curved reference at `L=3`. They check 216, 864, 2400 and 864
plaquettes respectively, totaling 4344 plaquettes and 3752 edges.
Every transformed plaquette is exactly the site-conjugated original
quaternion. Every boundary gauge is exactly the identity. The energy
hypothesis and the complete squared-link bound are checked with
`fractions.Fraction`, with no floating-point arithmetic. The fixtures
have noncommuting edges and a nonidentity interior relative gauge,
and include a non-small common gauge frame. Their prescribed column
roots lie on the principal arc; the rational construction gives the
required fractional powers as exact integer powers of those roots.

The additional curved-reference fixture has 864 nonidentity reference
plaquettes and includes noncommuting bottom and top boundary links.
It checks the conjugation issue directly on an example with genuine
curvature. General curved boundary data are covered by the analytic
covariant calculation above, not by an exhaustive claim for these
fixtures. The replay does not evaluate the full interacting gauge
integral or certify its cutoff-uniform estimate. I reran the updated
checker once after those concrete changes; the digest above pins its
final receipt.

## 5. Acceptance boundary

This is a genuine strengthening of the conditional supplier:
`L^12 log(beta)=o(beta)` is replaced by `L^6 log(beta)=o(beta)`,
and the permitted reference energy is increased from a multiple of
`L^(-8)` to a multiple of `L^(-2)`.

Existence of a qualifying reference remains an exterior condition.
The proof supplies no uniform probability or full-source bound on
the other exteriors. It therefore does not complete C14, C18, B02,
the multiscale induction, or the requested score threshold. No
canonical score update is justified by this note alone.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_positivity`.
