# Strict Wronskian for the complete original physical current

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/normalization`. Original Wilson–Majorana B08,
Issue 149, task `cliff40-15`, PR 166. Exact input:
`f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

The coordinating `/root` identified that excluding the polarized equality
case suffices even without proving two distinct absolute transition
energies. `/root/physical_current` independently checked the complete
coherent principal coefficient, the four-clover derivative and its pole
after the witness below was proposed. Distinct analytic review is recorded
separately. `/root/scope_review` confirmed, before final freeze, the
finite-polynomial preimage and physical-vector holomorphic continuation
arguments of section 4; `/root` is the distinct reviewer of the full
strictness theorem. No finite computation replaces an analytic
uniformity claim.

## 1. Statement

Keep the original compact SU(2) integral, one complete adjoint Majorana
field, every original clover leaf, the spatially summed full current and
the original point probe. Gauge links and spatial spin remain periodic;
the temporal Majorana spin structure remains antiperiodic. With the
original notation and normalization of [1],

\[
3\mid N,\qquad N\ge12,\qquad \beta=4/g^2>0,
\qquad |m|\le1/2592,\qquad 4\le t<N/2,
\]

the complete original readouts satisfy

\[
\boxed{c_1(t)\partial_0^c c_1(t)-c_2(t)\partial_0^c c_2(t)>0.}
\tag{1}
\]

The difference is the original centered lattice difference. In particular
(1) holds at every original separation \(t=N/3\), on the entire original
real mass cap and at every positive finite coupling. The result also
proves

\[
[T,T_\chi]\ne0
\tag{2}
\]

on the complete physical Hilbert space.

The proof supplies no closed-form lower rate for (1) as N varies. At a
fixed admitted N, continuity and (1) do imply a positive minimum on the
whole mass cap and every compact positive beta interval. Effective
evaluation of such minima, and the resulting actual-domain source and
response conditioning, are separate steps. No root or trajectory
existence is asserted here.

All vectors used below are test vectors in the unchanged physical Hilbert
space. The complete field law, transfer operator, source hierarchy and
partition function are retained. A matrix element used to contradict an
operator identity does not replace the source by that matrix element.

## 2. The exact consequence of a zero Wronskian

The full-source theorem [1, sections 3–4] proves the nonnegative complete
spectral sum, including both thermal orientations, all degeneracies and
zero transfer-energy differences. Its equality cases are exactly:

1. the full current occupies only zero absolute transfer-energy
   differences; or
2. it occupies exactly one positive absolute difference E and the full
   spinor cone is saturated with one common sign.

In the first case the current commutes with T. In the second case the
equality \(|a_j|=b_j\) and the displayed complete matrix-element formulas
in [1] force every ordered transition with larger transfer eigenvalue on
the left to have the same gamma-zero sign. The coherent adjoint
\(T_{\chi_a}^\dagger=(-C\gamma_0)_{ab}T_{\chi_b}\), and the
anticommutation of \(-C\gamma_0\) with \(\gamma_0\), give the opposite
sign for the reversed transition. Consequently either equality case
would imply the full four-spinor operator identity

\[
T T_\chi=e^{\pm E\gamma_0}T_\chi T
\qquad\text{for some }E\ge0.
\tag{3}
\]

Here E=0 includes the entire first case. No spectral subset is substituted
for the current. The bounded operators agree on every matrix element of
the complete physical transfer basis, so (3) is an operator identity.
It will be contradicted for every finite E and either sign.

## 3. The full differential expression and removal of common factors

Use the original \(\kappa=1/[2(m+4)]\), \(M_g=(vF_\kappa)^{1/2}\)
and K. The exact identities [1, section 2; 2, section 2] are

\[
T=(2\kappa)^{-6N^3}M_gKM_g,
\]

\[
T_\chi=(2\kappa)^{-12N^3}M_gK
\left[
vF_\kappa\!\left[\sum_x\chi^B(x)\right]
+\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}
\right]KM_g.
\tag{4}
\]

The square bracket in (4) is the complete first-order differential
expression. Every derivative of v and of the full coherent density,
every cubic fermion coefficient, both electric halves and all magnetic
leaves remain in it. The derivative is the original skew Haar derivative
\(D_i^j=L_e^j+R_b^j\), in its original based color frames.

On the real compact link space, \(vF_\kappa\) is smooth, strictly
positive and boundedly invertible at every admitted finite parameter.
K is selfadjoint, injective and smooth. A first-order differential
expression times K, or K times that expression, is bounded: in the latter
order Haar integration by parts differentiates the smooth kernel and
the complete smooth coefficient. All these operators preserve the
physical space. Thus the common M_g and K factors in (3) can be removed
using bounded invertibility, injectivity and dense range exactly as in
[2, section 3]. No inverse transfer power is applied to a physical
vector. The result is

\[
\begin{aligned}
&K\left[
vF_\kappa\!\left[\sum_x\chi^B(x)\right]
+\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}
\right](vF_\kappa)^{-1}\\
&\quad=e^{\pm E\gamma_0}(vF_\kappa)^{-1}
\left[
vF_\kappa\!\left[\sum_x\chi^B(x)\right]
+\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}
\right]K
\end{aligned}
\tag{5}
\]

on the full physical space. For clarity, before division by vF_kappa,
removal of the common outer factors gives vF_kappa times K times the
square bracket equal to exp(plus or minus E gamma-zero) times the square
bracket times K times vF_kappa. Both resulting operators are bounded.

## 4. What the Wilson convolution implies for exact polynomial tests

For the original Wilson weight,

\[
K(U,V)=\prod_{\ell\ \mathrm{spatial}}
\exp\!\left[-\beta+\frac\beta2
\operatorname{tr}_2(U_\ell^{-1}V_\ell)\right].
\tag{6}
\]

For any real smooth full-Fock section, applying K gives a holomorphic
function when any link is continued to SL(2,C). The integration variables
V remain on the original compact real Haar domain. On a compact set of
complex link arguments the integrand and all its derivatives are
uniformly bounded times the original integrable section. Differentiation
under the complete compact integral proves the assertion.

Only one complex variable is needed below. Set every direction-one
spatial link equal to diag(z,z^{-1}) and every other spatial link to the
identity. On an annulus \(0<a\le|z|\le b\), the absolute value of the
kernel (6) is bounded by

\[
\exp\!\left[\beta N^3\left(\frac{b+a^{-1}}2-1\right)\right].
\tag{7}
\]

Thus K of any real smooth physical section is holomorphic in z on C
minus zero. This is a statement about a physical vector after applying
K; no identity of unaveraged physical kernels is inferred.

Every physical section whose link coefficients are finite polynomials
has an exact finite-polynomial preimage under K. Indeed convolution
preserves the finite-dimensional space of polynomials of a fixed degree
in each link and its inverse. Its original strictly positive character
coefficients [3, section 6] make that finite linear map injective and
therefore onto. K commutes with the full gauge action, so uniqueness of
the preimage makes it physical. This constructs a test vector only; it
does not approximate K, its spectrum, the field integral or the source.

Apply (5) to that exact preimage. Its left side is K applied to a smooth
physical section. Since the constant four-spinor matrix
\(e^{\pm E\gamma_0}\) is invertible, the left-divided differential
expression in the right side of (5), acting on **every** physical
finite-polynomial test section, would consequently be holomorphic along
the complete one-variable family in (7). We next exhibit one for which
it has a nonremovable pole.

## 5. A physical polynomial that removes all multiplication remainders

Fix one original spatial site x. Let P_1(x) be the full length-N spatial
Polyakov loop starting at x in direction one, in its original based
frame. Let \(\Omega\) be the complete canonical Fock vacuum. It is
invariant under every site gauge transformation. Retain the canonical
creation row with its two original spinor labels, and form the physical
test section

\[
\sum_j
\bigl[\operatorname{Ad}(P_1(x))F_{12}(x)\bigr]^j
c_{x,j}^\dagger\Omega.
\tag{8}
\]

The spinor label is left open. Color is contracted in the original
adjoint frame. Both curvature and the based loop transform by that same
adjoint action, making (8) a genuine physical section. Each inverse of
an SL(2) link is its polynomial adjugate, so (8) is a finite link
polynomial. Its degree can grow with N; this causes no restriction on
the physical Hilbert space.

On the homogeneous flat family of section 4 every plaquette is the
identity. Hence (8) is identically zero there for every nonzero complex
z. When the first-order expression acts on (8), every zero-order term
therefore vanishes identically along that family wherever its coefficient
is defined. This includes all magnetic terms and every differentiated
coherent-density and cubic-fermion term. Their coefficients are not set
to zero and the source is not modified. Their product with this exact
test section is zero. The only surviving term differentiates the
curvature in (8); the derivative of the Polyakov loop is multiplied by
the vanishing curvature.

The original canonical source ordering [3, equation (8)] gives
\(F_\kappa[\lambda_{\rm annihilation}]=cF_\kappa\) and the
distinct creation ordering \(F_\kappa[\lambda_{\rm creation}]
=F_\kappa c^\dagger\), with the prescribed antisymmetric two-spinor
tensor in the original Majorana assembly. No factor of sqrt(2 kappa)
is missing: it is precisely the original canonical-to-hopping field
conversion. The exact inverse conjugation computed from [3, equations
(11)–(13)] is

\[
F_\kappa^{-1}cF_\kappa
=2\kappa B^{-1}c-B^{-1}A^\dagger c^\dagger,
\tag{9}
\]

where B and A are exactly the full spatial Wilson matrices of [3,
equation (1)]. In particular B is the identity on the canonical spinor
index tensored with

\[
B=1-\kappa\sum_{i=1}^3(T_i+T_i^{-1}).
\tag{10}
\]

The factors T_i here are the complete original spatial adjoint shifts.
For real links T_i^{-1}=T_i^dagger; the inverse expression gives its
holomorphic continuation. All adjoints in the imported real-link
coherent formulas are continued by those original algebraic link
expressions. The new complex variable z is not conjugated.

Take the vacuum matrix element of the result of the complete expression
acting on (8). The creation term in (9) gives two fermions and has zero
vacuum matrix element. The original other coherent source ordering is
also a creation operator after left division and has the same zero
vacuum matrix element. Thus the complete surviving vacuum matrix
element is determined by \(2\kappa B^{-1}\). This is evaluation of one
matrix element of the full current on the physical test (8), with both
coherent orderings accounted for.

## 6. The exact four-leaf derivative

For this calculation write R for the original three-color adjoint
matrix of diag(z,z^{-1}). The full based Polyakov loop has adjoint R^N.
Temporarily vary every direction-two link by the same left factor
\(e^{sT_j}\), where \(T_j=-i\sigma_j/2\) is the original generator.
At s=0, the derivatives of the four original ordered (1,2) leaves are

\[
(R-1)T_j,\qquad(1-R^{-1})T_j,
\qquad(1-R^{-1})T_j,\qquad(R-1)T_j.
\tag{11}
\]

The full original clover is one eighth of the sum of each leaf minus
its inverse. Since each unvaried leaf is the identity, its derivative
is consequently \((R-R^{-1})T_j/2\). Summing the original
\(D_2^j=L_e^j+R_b^j\) over every current site supplies twice this
uniform derivative: at direction-two identity links, left and right
variations agree and every link occurs once in each sum. Thus

\[
\sum_yD_2^j(y)F_{12}(x)=(R-R^{-1})T_j.
\tag{12}
\]

The analogous summed direction-one derivative is zero: either uniform
left or uniform right variation keeps direction-two links equal to the
identity and all these plaquettes flat. Direction-three derivatives
are absent from F_12. The spatial sum used here is the original full
sink sum, not a localized replacement current.

After contraction with the Polyakov dressing in (8), the complete color
trace from (12) is

\[
\operatorname{tr}_3\bigl[R^N(R-R^{-1})\bigr]
=(z^2-z^{-2})(z^{2N}-z^{-2N}).
\tag{13}
\]

The third color contributes zero because R fixes it. Both charged
colors remain in the trace. Without the Polyakov dressing their two
terms would cancel; that undressed test does not prove the theorem.

## 7. All spatial modes and the nonremovable pole

On the same homogeneous family, the full B in (10) is diagonalized by
the exact periodic spatial Fourier transform. In the two charged color
directions its eigenvalues, for every original momentum, are

\[
1-\kappa\bigl(z^{\pm2}e^{ip_1}
+z^{\mp2}e^{-ip_1}+2\cos p_2+2\cos p_3\bigr),
\qquad p_i=2\pi n_i/N.
\tag{14}
\]

The third color has the complete corresponding eigenvalues
\(1-2\kappa(\cos p_1+\cos p_2+\cos p_3)\).
All spinor multiplicities remain.

The original mass cap gives \(4+2m>2\). There is a positive real z>1
such that

\[
z^2+z^{-2}=4+2m=\kappa^{-1}-4,
\qquad
z^2=m+2+\sqrt{(m+2)^2-1}.
\tag{15}
\]

At this z the two charged zero-momentum factors in (14) vanish.
Every other original mode is regular. To verify this, the imaginary
part of a charged factor at positive real z forces \(\sin p_1=0\).
For \(p_1=\pi\), when present, the real kinetic sum is at most
\(4-z^2-z^{-2}<\kappa^{-1}\). For \(p_1=0\), equality requires
\(\cos p_2+\cos p_3=2\), hence both other momenta zero. The third
color is regular because \(6\kappa<1\). This argument covers all
original modes and all admitted periods.

The common vanishing denominator is

\[
1-\kappa(z^2+z^{-2}+4),
\tag{16}
\]

whose derivative at the positive root (15) is
\(-2\kappa(z-z^{-3})\ne0\). The two zero-momentum terms in the full
inverse have spatial matrix entries equal to the reciprocal of (16)
divided by \(N^3\); every remaining term in the exact inverse is
analytic there. Multiplying the complete vacuum matrix element of
section 5 by (16), and taking its value at (15), therefore gives

\[
\boxed{
\frac{4\kappa}{\beta N^3}
(z^2-z^{-2})(z^{2N}-z^{-2N})\,
(\gamma_0\gamma_2)_{a b}
}
\tag{17}
\]

on the original coherent annihilation spinor input, with the full
original output index a retained. The input in (17) is the canonical
creation row in (8); its two spinor labels remain open. The corresponding
creation-order vacuum contribution has already been evaluated as zero,
not omitted. The original gamma-zero gamma-two matrix is invertible;
its action on those two input vectors is injective. Thus (17) is a
nonzero complete four-spinor matrix element. Both real factors involving
z are strictly positive at (15), as are kappa, beta and N.

The calculation of (17) keeps all regular modes in the inverse; they
contribute zero only after multiplication by their common vanishing
denominator. No field or spectral truncation is made.

On the unit circle the homogeneous links are real SU(2) links. Equality
of the smooth physical vectors in (5) holds everywhere on the original
real link manifold: if their difference were nonzero at one point,
continuity and the full support of Haar measure would contradict its
zero Hilbert-space norm. Their equality therefore holds on the entire
homogeneous unit-circle family, even though that family itself has
Haar measure zero. The left-divided expression evaluated
on (8) has the rational one-variable continuation just computed; along
this family all its multiplication remainders vanish identically.
Its putative Wilson-convolution representative is holomorphic throughout
C minus zero by (7). The one-variable identity theorem extends their
equality from the unit circle to the punctured plane away from the
finitely many rational poles. Equation (17) proves that the pole (15)
is not removable. This is a contradiction.

Therefore (3) is impossible for every E>=0 and either sign. The complete
nonnegative sum and exact equality classification in [1] now prove (1).
Taking E=0 proves (2).

## 8. Verification and scope

The proof uses physical polynomial test vectors, the exact complete
coherent ordering, the original four-leaf clover, and the entire Wilson
convolution. It makes no assumption about an interacting spectral gap,
actual tuned masses, a reference law, a physical kernel before Gauss
averaging, or positivity of a background Pfaffian.

The complex family is only an analytic test of a purported identity
between physical vectors. No integration contour is changed and no
complex link is substituted into the physical probability law.

The adjacent exact verifier checks the full Clifford frame, inverse
coherent conjugation, the four leaves and their derivative, the complete
three-color trace, and explicit complete-mode examples. The written
argument in sections 4 and 7 proves the statements for every admitted
period and parameter; the finite examples do not establish that
uniformity by sampling.

The independently specified whole real mass cap is retained. The
theorem closes the previously open strictness issue for the actual
full-current Wronskian. Quantitative evaluation of its mass-cap minimum
and complete response losses is required before any B08.2.2.2 completion
claim. This note assigns no score by itself.

## Immutable inputs

The exact source bytes, Git blobs and SHA-256 values are recorded in
`source_registry.json` and copied under `inputs/`. All three entries were
retrieved at input f368a97fba6afa57ba472e898fe71144a4a1aa5d.

1. [Complete physical Wronskian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_local_current_control_20261128/normalization/inputs/physical_current_discrete_wronskian.md), blob `fea56c07aefea11f69174a4652f3d9c40f340e37`. Imports the full physical spectral formula, its exact equality cases, coherent adjoint and canonical normalization.
2. [Full physical current faithfulness](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_local_current_control_20261128/normalization/inputs/full_physical_chi_faithfulness.md), blob `ee95a1b141c71ea87b3517a13e53c56088ebb60c`. Imports the exact complete first-order expression, physical domains, smoothness and injectivity arguments.
3. [Complete source transfer theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md), blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`. Imports the full Gaussian density, both coherent source orderings, exact inverse conjugation matrices, physical transfer and strictly positive Wilson character coefficients.
