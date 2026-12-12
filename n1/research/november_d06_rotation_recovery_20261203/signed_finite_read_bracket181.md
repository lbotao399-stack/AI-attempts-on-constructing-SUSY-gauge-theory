# R181: odd Gaussian cancellation of the actual finite-read bracket with both true centered sources

D06 Issue #300, evidence PR #303. Parent
`73eeae02fb883e7bc3d1a98854b5335dbcbc1b81`; main
`f05edd12652ce05f09b14cd6e60ed7b399e4714e`. Original
spatial P / temporal AP signed Wilson–Majorana. Uses R178–R180
and main PR #528 spacetime limit (blob
`626607a1cbf3dc60934ca61aba658e8ec6a4ce16`) and its two-interval
extension (blob `d50a387d31d5d97ee7acae78a7f1fea702ab5124`).

## 1. Tested contraction and the actual signed law

Take fixed-degree polynomials R_M in the covariant gauge-multiplier
Laplacian as in R178 and p(H) in the original Hermitian spinor Wilson
operator. Their degrees and coefficient bounds are fixed independently
of N, beta and m. Let J_br be the actual original Wilson hopping
direction for a **fixed selected root row or fixed finite linear
combination** of the bracket coefficient L R_M W_br of R179, with
its physical Clifford, forward/backward, seam and given bounded
profile factors. It is not a freely chosen one-sided insertion.
Write
```
O_br = Tr(p(H) J_br)/2 .
```
Here the trace has finite spatial read about the chosen rows even
though p(H) is a global matrix. Its expectation is with the original
oriented Pfaffian P in the original signed normalized law
`E_P(G) = Z^(-1) ∫ e^(-β E_g) P G dU`, Z>0. Thus this
tests the original cofactor with its matrix filter replaced by a
fixed polynomial; the P factor is kept, not approximated by a
modulus or changed measure. This only asserts a result for that
fixed-read filter, not an approximate bound on a vanishing-v filter.

For each original scalar slot F_i take a fixed finite polynomial
log-mass reader of the R174/R179 type, i.e. a finite sum of scalar
traces of closed adjoint Wilson words with their actual Clifford,
mass and scalar coefficients and rooted placement. Subtract each
one's **true signed mean**. Keep the combined supports in at most
two intervals of independently bounded time width, either at
fixed separation or with arbitrary cyclic separation as in #528.
Within this constraint the allowed spatial placements and
translations are arbitrary. Use #528's own compact mass interval
J⊂(−1,∞), N≥36 and 4≤β≤B₀ log N, β→∞.
In the limit N also exceeds every fixed word length, so no
closed word here can wind; a seam-crossing contractible word
has product of its real AP edge signs equal to one.

## 2. Exact face-degree enhancement

Each term of the genuine row contribution contains two explicit
Lie curvature factors from W_br, linked by adjoint transports
and commutated in a common rooted fiber. No unscaled inverse
remains in the coefficients because the Hodge factor is a fixed
polynomial. In the spinor Wilson trace each hopping term carries
only its explicit Clifford factor and the adjoint color path.
After bringing the distinguished insertion to the loop root by
cyclicity, the color contraction is of the form
`Tr(ad(X) Ad(g))`, with X the transported commutator of two
explicit anchored face factors and g the unmarked closed path.
Backward link differentiation just transports this insertion
to the other end with its prescribed minus sign. The spin
trace, subtraction signs, and scalar profile multiply these
terms and are not collapsed to a different row.

A closed path of zero winding lifts to a closed signed-axis word
on Z⁴. Swap adjacent steps in different directions until the
word is grouped by axes, then cancel inverse neighboring steps.
Each swap changes transport by a conjugate, at the original
root, of an actual elementary face (possibly reversed).
Consequently g is an **ordered** product of finitely many
transported actual faces. This identity uses no Abelian
commutation assumption. The number of swaps and all supports
remain bounded by the fixed word length. In the adjoint,
```
R−I = Σ_h R₁⋯R_(h−1) (R_h−I),  R=Ad(g).
```
Each R_h−I itself is at least first degree in one actual
fundamental face difference and its conjugate, by the polynomial
formula for Ad and subtraction at identity; all other links
are unscaled path factors. Since Tr(ad X)=0,
`Tr(ad(X) R)=Tr(ad(X)(R−I))` exactly. Therefore
β^(3/2) O_br is a bounded-coefficient finite polynomial in
at least three scaled face factors (the two original Lie
factors and at least one actual factor from this telescope);
extra factors come with explicit nonpositive half powers of
β. Its leading free evaluation under #528 is homogeneous
Gaussian degree three. It may be zero for additional
particular choices, which does not affect the parity below.

For each closed adjoint color word in a scalar slot, R is real
orthogonal and the exact identity
```
Tr(R)−3 = −Tr((R−I)* (R−I))/2
```
applies. The same telescoping representation makes
β(F_i−F_i(flat)) a finite expression whose leading free
evaluation is homogeneous Gaussian degree two, with any
higher degree suppressed by explicit negative half powers.
This applies to sums of traces with the actual signed spin
and mass coefficients; no assumption of Wilson action
positivity for those coefficients. Under true signed centering,
β(F_i−E_P F_i) has leading Gaussian expression Q_i−E_G Q_i,
which is even under simultaneous sign reversal of all
Gaussian face variables.

## 3. Consequence and boundary

Apply the one- or two-interval #528 limit to each product of
these finite gauge-invariant polynomials and separately to
their scalar means. Its Gaussian law is the centered joint
curl law with exactly the prescribed orientations; it is
invariant under simultaneous reversal even with coincidences
and overlapping supports. Any independent ordered fermionic
Wick factor would retain the original AP/P signs and would
not affect this parity provided it carries no extra leading
face factor (the scalar slots above have none). The
homogeneous cubic bracket times the two centered even
quadratics has zero Gaussian expectation and hence
```
β^(7/2) E_P[ O_br (F₁−E_P F₁)(F₂−E_P F₂) ] → 0 .
```
More explicitly this follows by expanding the two centering
constants as scalar means before applying the finite-word
theorem; this imposes no pointwise smallness at fixed field.
It is compatible with the explicit nonzero weak-field
pointwise cubic diagnostic of R180. This is an o(β^-7/2)
statement in the declared finite-read family, not an
O(β^-4) rate from a bare parity argument. It neither moves
a macroscopic sum through the limit nor covers three
independently receding time groups, growing word degrees,
winding, full resolvent and resolvent-mass remainder,
true shrinking rational bands, true contacts or strict
all-AP R160 marked heat. No D06/H4 closure or route change.
