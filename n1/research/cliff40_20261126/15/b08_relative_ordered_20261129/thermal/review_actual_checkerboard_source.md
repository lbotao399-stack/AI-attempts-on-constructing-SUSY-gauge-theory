# Distinct review of the actual complete-source coefficient

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/thermal_interference`.
Task `cliff40-15`, Issue 149, PR 166. Scientific input:
`6e6b8a885167a7d4005d531344b4b8f713c34380`.

This is a distinct AI internal mathematical review. The reviewer
did not author the complete-density coefficient or coauthor the
score-cancellation calculation. The reviewed result is a local
calculation for the original complete kinematic operator. It is
not a relative estimate in the original physical thermal norm.

## Frozen evidence

| File under `../signed/` | SHA-256 |
| --- | --- |
| `actual_checkerboard_source_symbol.md` | `5dd850c3a50c49485f089b84e739b23edd3f4c3b78ab7b0ad7fe28548bf2b83a` |
| `verify_checkerboard_source_symbol.py` | `9967b3226aa942b9c016dd8a40576638c65bea8a2c3c247ab468ced39b797ef5` |
| `checkerboard_source_symbol_checks.json` | `262907f2fb9fb7e1c26e72baff8c1fbe6ca645bfcea7dcc4dcd87690d61c86f0` |

The reviewer read the complete manuscript and verifier, checked
the original canonical density and source dictionary, and reran
the three exact algebra check groups. The reviewer also retrieved
the cited primary elliptic-power theorem and checked its actual
hypotheses. The earlier draft's unproved assumption of a classical
square-root symbol was not accepted; the frozen manuscript repairs
that gap as detailed below.

## 1. Exact source placement and complete Fock coefficient

All original Haar generators and one-bond kinetic scores commute
with the full kinetic half-power. Extracting that half-power from
the two sides of the native source therefore gives equations
(1)--(2) of the manuscript with both outer transfer half-powers
still present. It uses no inverse kinetic operator on a thermal
column.

The full canonical density in equation (9) follows from the
original hopping density after multiplication by its complete
canonical normalization. Its two pairing factors and complete
exterior-power factor are retained. On a ket with one unoccupied
mode, every positive-degree right creation-pair term vanishes.
Between two such kets, every positive-degree left annihilation-pair
term changes the occupation and contributes zero. The remaining
matrix element of the complete density is exactly

\[
\det B_m\,\det(B_m^{-1})(B_m^{-1})^{-T}=B_m^T.
\]

This computes a matrix coefficient of the full operator; it does
not change that operator or remove Fock occupations from it.

The original forward spatial shift has matrix entry
`Ad U_(x,1)` from `x+e_1` to x. Consequently the reversed entry
of B_m is `-Ad U_(x,1)^(-1)/2`, as used in the manuscript.
The two displayed annihilator orders give precisely

\[
-\frac v2(\operatorname{Ad}U_{(x,1)}^{-1})_{1,3},
\qquad
+\frac v2(\operatorname{Ad}U_{(x,1)}^{-1})_{1,1}
\]

for source colors one and three. The color-three plus sign follows
from reversing the two annihilators in the bra-test state. The
color-two coefficient vanishes identically.

At the identity, the spatial potential is one and its first Haar
derivatives vanish. The derivative of the adjoint inverse has entry
`-epsilon_(k h u)` from color h to color u. Thus the only nonzero
first derivative for this source coefficient is exactly the
manuscript's equation (13), with color pair `j=1,k=2` and value
`+1/2`. The reversed-neighbor orientation and the sign are correct.

## 2. Exhaustion of source locations and both coherent families

For the annihilation source, its own mode must be one of the two
unoccupied modes of the bra-test state. Both occur at x, with the
same chosen canonical spinor position. A source at any other site,
color or spinor position cannot produce that bra. Positive-degree
pairing terms cannot repair this condition: they would leave too
many unoccupied modes. Thus the two color coefficients above
exhaust the annihilation family for this matrix element.

Their one-hole density coefficients connect only x and `x+e_1`.
For the stated lattice size these are distinct from the incoming
neighbor and the other directional neighbors. Only the outgoing
link `(x,1)` occurs in that matrix entry of B_m. The other first
link derivatives of the potential vanish at the identity.

For the creator family, a creation operator can act on the ket
only by filling its unique unoccupied mode at `x+e_1`. The result
is the fully occupied vector, with the sign fixed by the canonical
anticommutation relation. The complete density can then reach the
bra only through its single annihilation-pair coefficient. That
coefficient is an entry of `-A_can` joining two modes at the same
spatial site. The original nearest-neighbor expression has no such
entry, for any link values. It and all its link derivatives are
identically zero. Every original creator-source permutation or
sign therefore still multiplies zero.

This proves that neither another source location nor the other
coherent family cancels the transverse derivative. All four output
spinor positions remain through the original column of
`gamma_0 gamma_1`; its squared column norm is one. No spinor
position is discarded from the current.

## 3. What the square-root theorem supplies

The reviewer inspected Tamar Burak,
[Fractional powers of elliptic differential operators](https://www.numdam.org/item/ASNSP_1968_3_22_1_113_0.pdf),
section 4, Theorem 1 and its proof, pp. 124--126. The result applies
to elliptic differential operators on a compact smooth manifold
without boundary, with a suitable spectral ray and the stated
resolvent condition at zero. It supplies the pseudodifferential
fractional power and its symbol expansion.

For the single original SU(2) link, `I-4 sum_j(L_e^j)^2` satisfies
those hypotheses. Its principal symbol is positive away from the
zero cotangent and its full spectrum is `n^2>=1`. The positive
one-half power is therefore the classical operator required in
the manuscript. This theorem is applied to each original link,
not to a degenerate differential operator on the full link product.

The normal-coordinate coefficient calculation is correct. The
linear terms of the left and right Haar vector fields are
antisymmetric structure constants. Their contractions give zero
first derivatives of the bi-invariant metric and zero order-one
coefficient of the Casimir at the origin. Squaring the already
justified classical root then forces its order-zero coefficient
there to vanish. This establishes the stated radial score symbol
and leaves the separate constant `-I_1'/I_1` intact.

The positive Bessel-series coefficient comparison in equation (3)
is exact. The tail times the full one-link angular magnitude obeys
equation (4a). Commuting the Haar derivative across the smooth full
source, with its derivative retained, makes each tail/source/Haar
word bounded at fixed finite parameters. The frozen text keeps
these bounded terms in the operator and does not infer a pointwise
oscillatory estimate from their boundedness.

## 4. The full score contribution and surviving coefficient

In the chosen left symbol convention, the first source derivative
from the two radial-score orders has exactly the two contractions
in equation (16): one longitudinal in the bond cotangent and one
diagonal in the source and derivative colors. The only nonzero
source derivative has `j=1,k=2`, whereas the selected bond
cotangent has only color three. Both contractions are zero.

The other coordinate contribution differentiates the Haar vector
field coefficient. It contracts an antisymmetric structure constant
with two equal cotangent vectors and vanishes. The constant score
coefficient cancels between the outgoing and incoming endpoint
cotangents. The already retained Bessel-tail words have no
positive-order coefficient in the specified classical part.

For each direction-three link, the test input is exactly constant
on that entire SU(2) factor. The rightmost Haar derivative kills it
in one score order and in the two-sided epsilon word. The
rightmost centered score kills it in the other order, because the
constant representation has score zero. This argument keeps the
intervening full density and uses no radial symbol at a zero
one-link cotangent.

The exact two-sided Haar reduction in equation (14) has the
correct outgoing and incoming Lie signs. Its endpoint term has
zero first symbol. The remaining transverse term has coefficient

\[
\frac{2}{\beta^2}\,\epsilon_{231}\,
\frac12\,\mathrm i\,(\gamma_0\gamma_1)_{ab}
=\frac{\mathrm i}{\beta^2}(\gamma_0\gamma_1)_{ab}.
\]

It is consequently a nonzero order-one coefficient of the stated
classical part of the complete middle remainder, with the bounded
tail retained as in section 2 of the manuscript. The leading
current and remainder cancellations at the specified covector
are both correct. The off-site coefficient is independent of m.

## 5. Physical and verification scope

For even N, the alternating cotangent is periodic. Its incoming
and outgoing sum vanishes, and its outgoing-minus-incoming sum
over directions is zero. The latter is precisely the annihilation
of the infinitesimal gauge-orbit tangent at the identity links.
The stabilizer of that configuration is not ignored.

This horizontal cotangent is not a physical Hilbert-space state.
The chosen Fock bra and ket are charged coefficient tests. Neither
their use nor the common-frequency test constructs a state in the
full gauge-invariant thermal trace. The frozen proof makes no
contrary assertion.

The reviewer reran all three algebra groups. Their occupation
labels contain all `279936` canonical modes at N=36; they check
canonical signs and coefficients without evaluating the full
density or restricting the model's Fock space. The finite N=36
checkerboard sums corroborate the displayed formulas; the
extension to every even N is the manuscript's explicit parity
calculation. The external elliptic-power theorem and the domain
arguments are analytically reviewed, not certified by that script.

## Acceptance decision

The frozen result is accepted as an exact diagnostic of the
complete original source and of the specified local operator
coefficients. The revised square-root and bounded-tail arguments
support the manuscript's narrowed symbol claim.

It proves no lower bound, upper bound or impossibility theorem
for the actual physical separated-current ratio. In particular,
the outer transfer factors, both original thermal arcs, the signed
source and full electric/magnetic interference still require the
requested direct relative estimate. No physical numerator sign,
admissible mass or vanishing mass residual follows. This review
awards no additional credit and makes no ledger or assessment
change. The full interacting N=36 integral was not executed.

**Signed:** ChatGPT, GPT-6 Astra Pro,
`/root/thermal_interference`, distinct AI internal reviewer.
