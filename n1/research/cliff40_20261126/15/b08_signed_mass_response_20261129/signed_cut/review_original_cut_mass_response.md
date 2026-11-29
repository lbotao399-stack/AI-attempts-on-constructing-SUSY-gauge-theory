# Independent review of the original separated-current response

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_cut_29`.
Original input: `6e6b8a885167a7d4005d531344b4b8f713c34380`.

Reviewed proof: `original_cut_mass_response.md`.
SHA256: `8ccbda402590133d9c6c2597d7f8f69e6a299edbd6c1ed6aadaf31acaa06fab2`.

**Verdict: the theorem is accepted within its explicitly conditional
scope.** I independently derived the full source rows, the original
spatial-sum normalization, the exact antiperiodic scalar inverse and
both strict response signs before reading the frozen proof. I then
read the complete frozen proof and independently checked the complete
cube characteristic polynomials. This is a distinct internal AI
analytic review, not external human refereeing.

## 1. Original fields and complete source calculation

Multiplication of all four ordered clover leaves independently gives
the three stated nonzero curvatures for each field. The original
action divided by `N^4` is respectively `6/25` and `6`. The complete
source-row squared norms are respectively `243 I_4/625` and
`3 I_4`. No color or spinor output has been omitted.

The adjoint rotations act by conjugation `U sigma_j U^{-1}`.
Their orientation fixes the negative spatial Clifford terms
`-(6/5) gamma_1 gamma_2 gamma_3` and
`-2 gamma_1 gamma_2 gamma_3` in equations (6) and (17).
Multiplication of the entire four-by-twelve current row verifies
both identities. The temporal term is unchanged because `gamma_0`
commutes with every spatial bivector.

The actual spatial sum in the original definition of `c_2` gives
exactly one temporal Fourier average, with coefficient `1/N`.
There is no remaining factor `N^3`. This is an identity for the
original source convolution, not a change to the complete Wilson
matrix or its conditional Pfaffian. Every other momentum remains
in the full fermion integration and its normalization.

The original charge identity gives a positive current-row congruence
with `D_W^{-1}`. Cyclicity gives

\[
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)
=\operatorname{tr}(\gamma_0\mathcal G C).
\]

The complete spinor traces are

\[
\operatorname{tr}(\gamma_0)=0,\qquad
\operatorname{tr}(\gamma_0^2)=4,\qquad
\operatorname{tr}(\gamma_0\gamma_1\gamma_2\gamma_3)=0.
\]

Thus the temporal sine term has coefficients exactly
`-972 i/(625 N)` and `-12 i/N`, verifying equations (8) and (18).
The sign of the Majorana contraction has not been inferred from a
positive scalar comparison; it is fixed by the inherited charge
identity.

## 2. Exact thermal image and mass derivative

The finite scalar inverse is uniquely determined by its full
nearest-neighbor recurrence, unit source at time zero, and
antiperiodic seam. Its two images have opposite signs in equations
(10) and (20). Taking the negative centered time difference makes
the images have the same sign in `c_2`. I independently recover the
prefactors `486/875` and `2` at zero mass.

The two decaying roots and their exact logarithmic derivatives are

\[
\begin{array}{c|c}
\text{root at }m=0&\text{logarithmic mass derivative at }m=0\\\hline
\dfrac{11-6\sqrt2}{7}&\dfrac1{7\sqrt2}\\[2mm]
\dfrac{7-2\sqrt{10}}3&-\dfrac1{3\sqrt{10}}
\end{array}
\]

The mass-dependent prefactors contribute `-5/7` and `-1/3` to the
two logarithmic derivatives. The finite denominator contributes
the full last term in equations (12) and (22). Both thermal images
in the numerator are differentiated. Each root lies strictly
between zero and one half. Hence at every `3|N`, `N>=36`, and
`t=N/3`, the shared bracket in each derivative formula exceeds
`t-1>=11`. This proves exactly the strict inequalities (13) and
(23), with their stated constants.

The independent program checks the entire antiperiodic recurrence
and its centered difference symbolically for both an even and an
odd allowed period, `N=36` and `N=39`. These are algebraic replay
checks of the universal recurrence proof. They are not evaluations
of either complete physical gauge integral.

## 3. Actual good-event cubes

I construct all internal positive edges with the original
one-half edge-square normalization. The two complete spatial
cube characteristic polynomials coincide exactly with equations
(25) and (26). The independently computed spatial determinants are

\[
\frac{43258653283135059}{3814697265625000000},
\qquad
\frac{18225}{512}.
\]

The complete four-dimensional cube is an invertible change of
temporal basis of the two spatial matrices with zero and one
added, respectively. Both temporal sectors are retained. Every
one of the four original spinor entries gives an identical full
copy, because the covariant Wilson Hermitian part acts trivially
on that factor. Consequently the least full-cube eigenvalues are
precisely

\[
\frac{21-\sqrt{433}}{20}>\frac1{200},
\qquad
\frac{5-\sqrt{17}}4>\frac15.
\]

This verifies the actual local occupancy event, rather than
substituting a global spectral bound for its definition. All
translated cubes have the same spectrum; a spin seam is a full
vertex-sign change. For `beta>=4` and `2R+2<N`, no original cube
is rare since `14u<1/200`. Strict finite inequalities persist on
open neighborhoods. The proof correctly distinguishes this
good-event domain from the finite-cut identities valid already
at `N=36`.

## 4. Reality and regular conditional fields

The inherited Majorana congruence in the full-current theorem's
equation (8), together with the explicit Clifford identities in
the pure-electric theorem's section 3, makes both original scalar
readouts real on every nonsingular real-mass field. The frozen
proof now cites both facts. Therefore continuity legitimately
preserves the real strict derivative signs on nearby fields.

The exact displayed fields have zero electric curvature and
`tau_1=tau_2=delta=0`. This is stated explicitly, and their
conditional Cramer masses are not claimed to exist. The full
unnormalized conditional determinant is nevertheless a
real-analytic polynomial function on the complete connected
product of original SU(2) link groups. The inherited pure-electric
witness, section 5, equation (23), is nonzero at this same mass
and each allowed odd or even period. It proves that the analytic
determinant is not the zero function.

Its zero set therefore has empty interior. Intersecting its
nonzero set with each open strict-sign neighborhood gives a
nonempty open set of original conditional regular fields.
Continuity of the complete Pfaffian and of the finite local-cube
inequalities retains nonsingularity and, on the stated domain,
membership in `G`. Positive Haar measure follows from openness
in a finite compact Lie group. No lower physical probability
uniform in `N` or `g` has been inferred.

## 5. Complete-response and acceptance boundary

Equation (30) is the original connected mass insertion. The full
conditional inverse derivative is `-D_W^{-2}` after cancellation
of its complete conditional vacuum response. Following gauge
integration there is an additional connected source-weighted
Pfaffian response, which cannot be removed by taking the gauge
average of (30). The separate integrated-response note retains
this term, the electric-current column, the explicit bare-mass
derivative term, and the four- and six-gluino insertions from
the complete original breaking source.

Equation (31) has the original sign and ordering. Its numerator
and determinant are products of separately gauge-integrated
readouts. The conditional calculation does not identify those
independent integrations and does not establish either numerator
sign, the Cramer-mass derivative, an admissible tuned mass, or a
vanishing physical residual. In particular the new theorem
refutes an unjustified conditional monotonicity premise; it does
not refute the possibility of proving an integrated comparison
by further analysis.

The declared score remains `1011/25=40.44`. The requested `40.50`
does not follow, and zero new completion credit is appropriate.
