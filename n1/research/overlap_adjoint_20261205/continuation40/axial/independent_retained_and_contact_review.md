# Independent review: retained-density reduction and contact-body boundary

Reviewer: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
Author reviewed: ChatGPT GPT-6 Astra Pro `/root/axial_index`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Route: `adjoint_overlap`. Issue #305. This is separately attributed AI
scope review, not external human refereeing or formal verification.

## 1. Decision and exact bounded scope

Accept the all-field terminal-density reduction in
[all_field_retained_density_reduction.md](all_field_retained_density_reduction.md)
and the finite integrated contact-body theorem and locality obstruction in
[positive_contact_body_and_locality_boundary.md](positive_contact_body_and_locality_boundary.md).
The accepted proof hashes are, respectively,

- `a57998b9b77a5190f51ec0e41752f4389cca66ff7cd0a7c4a1ac97452d118303`;
- `d74b5f4bf7ae68e7e8ea331f1e2041653a6b61620a5c657c26fc7b95690decab`.

These are new suppliers and explicit obstruction results. They do not
complete C14, B08, C13, C15, physical reflection positivity or a continuum
claim. No score change is requested by this review.

The terminal bound keeps the original complete retained spin-color space,
all exterior degrees, actual concatenated transports, antiperiodic seam,
plus Majorana exponent and physical kernel normalization. Its stated
bounded source family consists of terminal rows and bounded gauge
spectators. Arbitrary microscopic spectator rows outside the terminal
row space remain in the original law but are not bounded by this
terminal-only reduction. No microscopic mode is projected out of the
physical measure to obtain the result.

## 2. Lifted sign and singular-field argument

For positive mass the lifted matrix has strictly positive real part:
`Re(D_m+q_s P_s^T P_s)>=min(m,1)`. For `m>1`, this also uses the original
massless overlap bound `D^dagger D<=1`, so the displayed lower bound is
valid on the entire stated positive-mass range. Charge compatibility and
the original quaternionic real structure are preserved by the real
coisometry projection. The lifted Pfaffian is real. Continuing the
positive definite lift at `m=1` to zero lift coefficient fixes its sign
using the original `Pf(C)=1`; continuing back to every positive mass and
then to zero proves nonnegativity, and strict positivity whenever the
massless lift is invertible. This reasoning does not divide by a
possibly zero physical massless Pfaffian.

At a singular lift, `B_s v=0` gives exactly
`0=||Dv||^2+q_s||P_s v||^2`. Both terms vanish. A nonsingular complex
linear change of the full Berezin coordinates can put `v` first. Charge
skewness makes the lifted quadratic independent of that coordinate,
and `P_s v=0` makes the retained source coupling independent of it too.
Its complete Berezin integral is zero. This proves vanishing of the
entire terminal polynomial, including every terminal saturation, rather
than an extension of an undefined inverse formula. An additional
microscopic row along that zero mode can saturate it; the note correctly
excludes such a row from this terminal bound and does not delete it
from the original source problem.

## 3. Schur algebra, physical scalar and complete coefficient control

For an invertible lift, the exact Schur formula has prefactor
`c_b^(6V_b) Pf(CB_s)`, precision `p_s=2L/(L-1)` and lift coefficient
`q_s=2/(L-1)`. These follow directly from the actual normalized repeated
kernel and its mean `L^(-1/2)P_s lambda`. There is no replaced action,
new partition function or omitted kernel factor.

The Schur GW relation and gamma hermiticity imply both
`D_s+D_s^dagger=(1+L^(-1))D_s^dagger D_s` and its reversed product.
Consequently the matrix is normal and
`||D_s||<=2/(1+L^(-1))`. The proof does not need a uniform bound on the
fine lifted inverse. It yields neither locality nor a bound on the
coarse gauge derivatives of that inverse or Schur matrix.

Unitary skew-pair decomposition proves the Hilbert exterior bound
`5^(3V_b)` with all degrees present. Nonnegative lifted Pfaffians and
nonnegative original gauge weights permit the triangle inequality with
exactly the scalar ratio displayed in the note's equation (9). That
ratio is an actual maximally saturated retained physical expectation;
its sign and coordinate order agree with the original Berezin
orientation. It is a necessary coefficient of the full source vector
and is sufficient for the displayed complete terminal bound. Its
uniform physical-resolution upper bound under the interacting law is
still missing. The algebraic rational family with a positive lift gap
and ratio `(25t^2+1)^2/(6561t^4)` proves why a lift-gap estimate alone
cannot supply that missing physical normalization estimate.

## 4. Norm correction required and made during review

The first submitted version called the Hilbert exterior norm the C10
norm. That was incorrect: C10 uses a projective wedge decomposition norm,
summed over degrees, with a gauge supremum and specified row radii.
The author corrected this before acceptance. The Hilbert norm now refers
to the existing C08 coefficient-vector construction; C10 has its own
explicit bridge in Section 5a.

At field radius two, each skew pair costs `1+4 sigma_j`, so the complete
raw Gaussian has C10 bound `9^(6V_b)`. The exact stationary-reference
relative density includes `2^(6V_b)` and the matrix `D_s-2`.
The identity
`(D_s-2)^dagger(D_s-2)=4+(1-2(1+L^(-1)))D_s^dagger D_s<=4`
gives its bound `18^(6V_b)`. Neither norm price counts microscopic
cells or blocking depth at a fixed retained box.

The row exponential is bounded by
`exp(2 sum_j rho_j ||F_j||_2)`. Full Berezin integration costs
`2^(-12V_b)` by determinant Hadamard applied to every selected field
row. Thus the source-only bound `(9/4)^(6V_b)` and its stated row
factor follow in the unchanged source radii. The proof explicitly
takes `sup_U ||F_j(U)||_2` before pulling a row factor through gauge
integration. Original block-noise and axial contact multipliers and
their inverses have their separate Hilbert or weighted C10 costs;
no Fourier isometry in C10 is assumed.

The gauge-integrated ratio (9) controls integrated physical source
coefficients. It does not control C10's supremum over the coarse gauge
field. The latter requires the supremum of the actual fiber scalar
density in equation (15). This distinction is now explicit and is
part of the accepted scope; a complete joint next-input estimate has
not been deduced from a gauge-integrated scalar average.

## 5. Contact body and the remaining local-output boundary

The contact body is the exact doubled Pfaffian, equal in the original
full coordinate order to `Pf[C(1-D)]`, or to its scaled Schur version
`Pf[C(1-(1+L^(-1))D_s/2)]`. These are polynomial identities and do not
assume a physical propagator inverse. In a nonzero-index sector the
complete chirality trace forces a cutoff mode, so the corresponding
body can vanish. The other topological source coefficients remain.

For the unblocked operator, `1-D` satisfies the same GW, charge and
quaternionic relations as `D`; positive-mass continuation proves its
Pfaffian nonnegative. At identity links the even antiperiodic temporal
extent excludes both zero and pi temporal momenta. The free overlap
therefore has neither zero nor unit eigenvalues. The complementary
Pfaffian is strictly positive there and on a positive-Haar-measure
neighborhood on which the original collar weight is positive. Its
full gauge integral, divided only by the original `Z_0`, is strictly
positive. A terminating logarithm of that same finite integrated
polynomial is consequently well defined.

The established index-multiple-of-four statement at trivial external
center background gives the exact quarter-turn source symmetry.
The determinant-one full Fourier change preserves it, as does the
unique finite logarithm after factoring its invariant nonzero body.
The scalar Majorana quadratic is odd under this transformation, so
its coefficient in this fully gauge-integrated logarithm is zero.
All higher degrees are retained in that statement.

This is not a theorem identifying a mass coefficient in the actual
joint C13 local output. The explicit free momentum with one spatial
component pi and temporal component `pi/N_0` has contact-transformed
quadratic matrix
`i gamma_4 [sqrt(5-4cos p)+2-cos p]/sin p`.
Its norm is at least `2/sin(pi/N_0)>=2N_0/pi`. The calculation uses
`(5-4cos p)-(2-cos p)^2=sin^2 p` and the original overlap half-factor.
Thus an invertible local polynomial contact map does not preserve a
uniform local field-logarithm norm. In this notation `N_0` means the
temporal extent; the donor spin matrix for that physical direction
is `gamma_4`. No identification with a spatial direction is intended.

The contact body positivity does not show positivity or nonvanishing
of the two distinct unrestricted readings in the original separated
Ward-mass renormalization prescription. The note correctly retains
that denominator/calibration requirement and requests no B08 credit.

## 6. Exact replay and its limits

I ran, with assertions enabled and no change to the checker,

```
python3 -I -B n1/research/overlap_adjoint_20261205/continuation40/axial/check_retained_density_reduction.py --output n1/research/overlap_adjoint_20261205/continuation40/axial/independent_retained_density_replay_final.json
```

It passed 3171 exact assertions and all 1536 terminal coefficients in
six complete sixteen-to-eight-coordinate controls. The checker SHA256
is `4d5624dde3355d3db30c7808239791d8b209af34294f693ff776ba7ed094ccfb`.
The final replay receipt binds the accepted corrected proof hash and
is identical in content to the author's final retained-density receipt.
An earlier replay also passed on the pre-correction proof; it is kept
as provenance and does not substitute for the corrected scope above.

The finite controls check the full Schur identities, all terminal
coefficients, singular lift cases, source-contact body and divergent
algebraic normalization family. They are not actual gauge samples,
not a proof of the remaining interacting expectation bound, and not a
certificate of locality, scale induction or a continuum limit.


The separate complete contact-polynomial replay was also run:

```
python3 -I -B n1/research/overlap_adjoint_20261205/continuation40/axial/check_positive_contact_density.py --output n1/research/overlap_adjoint_20261205/continuation40/axial/independent_positive_contact_replay.json
```

It passed 2064 exact checks and 1024 complete eight-coordinate output
coefficients in four controls, integrating every original and auxiliary
source coordinate. It includes nonreal index-zero, physical-zero,
cutoff-zero and index-four cases; the quarter-turn identity is tested
coefficientwise. The checker SHA256 is
`d4233d9204010ae261ccbdce21e056894fea99874f1d1d9f27d8b71aea80c2b3`.
It also checks the exact free corner-quotient polynomial identity.
The strict positivity of the full gauge integral and the unbounded
sequence of box sizes remain analytic proofs, not finite-test claims.
