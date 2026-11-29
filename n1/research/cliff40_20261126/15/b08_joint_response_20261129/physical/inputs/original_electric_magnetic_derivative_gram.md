# Strict centered response of the original electric and magnetic currents

27 November 2026, America/Los_Angeles; 28 November 2026 UTC.
Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/independent_science`. Issue 149, task `cliff40-15`,
PR 166. Exact input: `1720a3f3f4ee8fa7eec212b41b415f98b860664a`.
This is a bounded actual-model result submitted for distinct internal AI
review. It changes no acceptance condition, source, score or trajectory.
The input Wilson score remains `202/5 = 40.40`.

The author supplied the electric extension and the nonflat magnetic
polynomial witness. Coordinating `/root` emphasized the real-source
scope, proposed the stronger constant-spinor-twist corollary in
(22a)–(22b), and the direct norm identity and margin in (24a), (27a).
`/root/tuning_analysis` supplies the distinct whole-proof review and
an independently written verifier. These are internal AI reviews,
not an external human review or a formal proof-system certificate.

## 1. Statement and the original complete thermal form

Retain the complete compact Wilson law, the adjoint Majorana field, the
original physical Hilbert space and partition, every clover leaf, all
spatial sites and all four output spinor positions. Spatial gauge and
spin boundaries remain periodic; the temporal spin boundary remains
antiperiodic. Work on the already admitted domain

\[
3\mid N,\qquad N\ge12,\qquad \beta=4/g^2>0,
\qquad |m|\le1/2592,\qquad 4\le t<N/2.
\tag{1}
\]

The integer separation includes the original prescription `t=N/3`.
Use the original two complete terms `chi^E, chi^B` of `chi=chi^E+chi^B`,
their complete two-step marked kernels, and the thermal form already
defined in [the physical independence theorem][independence]:

\[
\langle\Phi,\Psi\rangle_t=
\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm physical}
\left[T^{N-t-2}(T_{\Phi_a})^\dagger T^{t-2}T_{\Psi_a}\right].
\tag{2}
\]

The sum contracts every original spinor output. The centered difference
acts on the separation in (2), with the original partition held fixed.
The result is

\[
\boxed{
[T,T_{\chi^E}]\ne0,\qquad [T,T_{\chi^B}]\ne0.}
\tag{3}
\]

In fact no nonzero real scalar linear combination of these two complete
marked columns commutes with `T`. Therefore the following **real
symmetric** matrix is strictly positive definite:

\[
\boxed{
-\partial_0^c
\begin{pmatrix}
\langle\chi^E,\chi^E\rangle_t&
\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\\
\operatorname{Re}\langle\chi^E,\chi^B\rangle_t&
\langle\chi^B,\chi^B\rangle_t
\end{pmatrix}>0.}
\tag{4}
\]

The assertion in (4) concerns real combinations preserving the original
Majorana coherent adjoint. It does not assert that the centered
derivative of (2) is positive for arbitrary complex source combinations.
The result is strict at each admitted finite parameter; no explicit
lower rate as `N` varies is supplied.

This is stronger than the already established undifferentiated thermal
Gram positivity. It still supplies no unconditional sign or nonvanishing
of the original mixed response `tau_1, tau_2`. Section 5 gives their exact
constraints, retaining this distinction.

## 2. The complete electric pole survives in every combination with an electric term

The original exact source formula and coherent normalization are
[the strictness theorem, equations (4), (9) and (10)][strict]:

\[
T=(2\kappa)^{-6N^3}M_gKM_g,
\qquad \kappa=\frac1{2(m+4)},\qquad M_g=(vF_\kappa)^{1/2},
\tag{5}
\]

\[
T_{\chi^E}=(2\kappa)^{-12N^3}M_gK
\left[\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}\right]KM_g,
\tag{6}
\]

\[
T_{\chi^B}=(2\kappa)^{-12N^3}M_gK
\left[vF_\kappa\!\left[\sum_x\chi^B(x)\right]\right]KM_g.
\tag{7}
\]

Both electric half-clovers, the derivative of the complete density,
the original cubic terms, the distinct creation and annihilation
orderings, and every magnetic clover remain in (6)–(7). A combination
that commuted with `T` would obey the full middle-expression identity
of [the strictness theorem, equation (5)][strict] with `E=0`, by the
same bounded-invertibility, injectivity and dense-range argument.
No inverse transfer power is used.

Apply that identity to the exact Wilson-convolution preimage of the
physical polynomial test in [the strictness theorem, equation (8)][strict].
On its homogeneous flat complex-link family, that polynomial vanishes
identically. Every multiplication term of both currents therefore
vanishes on the test, including every magnetic term. The surviving
term differentiates the complete original curvature in that test.
Consequently the complete nonremovable pole coefficient is the scalar
electric coefficient of the combination times the already calculated
full four-spinor value

\[
\frac{4\kappa}{\beta N^3}
(z^2-z^{-2})(z^{2N}-z^{-2N})(\gamma_0\gamma_2)_{ab},
\qquad z^2+z^{-2}=\kappa^{-1}-4=4+2m.
\tag{8}
\]

The original canonical input spinor row is retained; the output index
`a` is free. Every factor in (8) is nonzero at the positive real root
`z>1`. The other coherent ordering has zero vacuum matrix element
because it creates two fermions on that physical test; it is accounted
for in the imported calculation. The entire Wilson convolution is
holomorphic there. Thus the same contradiction proves noncommutation
for every real combination with nonzero electric coefficient. The
electric assertion in (3) is its special case.

This use of the existing pole proof is an extension to the original
electric term and its combinations, not a new proof of the accepted
full-current strictness theorem. The magnetic term is still present
in every combination under discussion; its multiplication on this
particular vanishing test is exactly zero.

## 3. A separate physical polynomial excludes a commuting magnetic current

The case with zero electric coefficient needs its own witness. Continue
every original direction-one spatial link to `diag(z,z^{-1})`, set every
direction-two link to `(I_2+i sigma_1)/sqrt(2)`, and every direction-three
link to the identity. The matrices `sigma_i` and the anti-Hermitian
generators `T_i=-i sigma_i/2` are the original SU(2) convention. On
`|z|=1` this is an original real compact-link configuration.

For the following explicit multiplication, write `U_1,U_2` for these
two original link matrices. The four original ordered clover leaves
are, in their prescribed order,

\[
U_1U_2U_1^{-1}U_2^{-1},\quad
U_2U_1^{-1}U_2^{-1}U_1,\quad
U_1^{-1}U_2^{-1}U_1U_2,\quad
U_2^{-1}U_1U_2U_1^{-1}.
\tag{9}
\]

Taking one eighth of the sum of each leaf minus its inverse gives
exactly

\[
F_{12}=\frac14
\begin{pmatrix}
0&i(z^2-z^{-2})\\-i(z^2-z^{-2})&0
\end{pmatrix},\qquad
F_{13}=F_{23}=0.
\tag{10}
\]

Thus, in the original generator basis, only the color-two coefficient
of this curvature is nonzero, with

\[
F_{12}^{\,2}=-\frac i2(z^2-z^{-2}),\qquad
(F_{12}^{\,2})^2=-\frac14(z^2-z^{-2})^2.
\tag{11}
\]

The superscript `2` here is the original color index; the exterior
square in the second expression is an ordinary scalar square. The
equalities `F_{13}=F_{23}=0` follow because all direction-three links
are identities, so each of their four leaves is exactly the identity.
Nothing in the source or field law has been deleted.

Let `Omega` be the complete canonical vacuum already used in the
strictness proof. Use the physical polynomial section

\[
\sum_{x,j}F_{12}^{\,j}(x)c_{x,j}^{\dagger}\Omega,
\tag{12}
\]

with the two original canonical creation spinor labels left open.
The curvature and creation row transform in the same based adjoint
frame, so their color contraction is physical. Its link coefficients
are finite polynomials, since the inverse of an SL(2) link is its
polynomial adjugate. The exact finite-polynomial Wilson-convolution
preimage therefore exists by [the strictness theorem, section 4][strict].

If the complete magnetic mark commuted with `T`, removing the common
factors in (5) and (7) would give

\[
K\left[vF_\kappa\!\left[\sum_x\chi^B(x)\right]\right]
(vF_\kappa)^{-1}
=
(vF_\kappa)^{-1}
\left[vF_\kappa\!\left[\sum_x\chi^B(x)\right]\right]K.
\tag{13}
\]

Apply (13) to that preimage. Its left side is the Wilson convolution
of a smooth real physical section. The same compact-integral argument
as in [the strictness theorem, section 4][strict] makes it holomorphic
for every `z` other than zero. The direction-two links are fixed real
SU(2) links, so the identical annular kernel bound used there still
applies. Its right side is the left-divided magnetic expression acting
on (12), whose vacuum matrix element can be evaluated exactly.

The complete coherent annihilation ordering is

\[
F_\kappa^{-1}cF_\kappa
=2\kappa B^{-1}c-B^{-1}A^\dagger c^\dagger,
\qquad
B=1-\kappa\sum_{i=1}^3(T_i+T_i^{-1}).
\tag{14}
\]

Here `A,B,T_i` have their original spatial Wilson meanings in the
coherent source theorem; the `T_i` in (14) are the original shifts,
not the SU(2) generators in (9)–(11). The creation term in (14) and the
other coherent source ordering create two fermions on (12), and hence
have zero vacuum matrix element. All their coefficients are retained.
The exact remaining vacuum matrix element is therefore determined by
`2 kappa B^{-1}`.

On the homogeneous family in (9), the color matrices in the zero
spatial Fourier mode obey

\[
\begin{aligned}
\operatorname{Ad}(U_1)+\operatorname{Ad}(U_1)^{-1}
&=\operatorname{diag}(z^2+z^{-2},z^2+z^{-2},2),\\
\operatorname{Ad}(U_2)+\operatorname{Ad}(U_2)^{-1}
&=\operatorname{diag}(2,0,0).
\end{aligned}
\tag{15}
\]

Including direction three, the three complete zero-mode factors of `B`
are exactly

\[
\operatorname{diag}\left(
1-\kappa(z^2+z^{-2}+4),\quad
1-\kappa(z^2+z^{-2}+2),\quad
1-4\kappa\right).
\tag{16}
\]

Both the test coefficient in (12) and the original spatially summed
magnetic coefficient are constant on this family. In the full inverse,
the exact spatial sums therefore give

\[
\sum_{x,y}(B^{-1})_{x2,y2}
=\frac{N^3}{1-\kappa(z^2+z^{-2}+2)}.
\tag{17}
\]

Equation (17) follows either by the full finite Fourier transform or
by applying the original full periodic difference operator to the
constant color-two vector. In the Fourier version every original mode
is retained and the exact sum of its phase over all sites is zero
unless the momentum is zero. It evaluates the complete inverse on a
particular physical test; it makes no restriction on the physical
Hilbert space, transfer operator or field integration.

Combining (10)–(17), the complete vacuum matrix element is

\[
\boxed{
-\frac{\kappa N^3(z^2-z^{-2})^2}
 {2[1-\kappa(z^2+z^{-2}+2)]}
(\gamma_1\gamma_2)_{ab}.}
\tag{18}
\]

The output spinor is complete; the canonical input row remains open.
The full Clifford identity
`(gamma_1 gamma_2)^dagger(gamma_1 gamma_2)=I_4` shows that its action
on those input rows is injective.

The original cap gives `6+2m>2`. Consequently the denominator in (18)
has a positive real root `z>1` specified exactly by

\[
z^2+z^{-2}=\kappa^{-1}-2=6+2m,
\qquad z^2=m+3+\sqrt{(m+3)^2-1}.
\tag{19}
\]

Its derivative is `-2 kappa(z-z^{-3})`, which is nonzero. The numerator
in (18) is also nonzero there. Thus (18) has a nonremovable simple pole.
Additional singularities of other complete inverse entries cannot
cancel (18), because (17) is an exact rational identity for the complete
matrix element on the open set where the full inverse exists, and
hence throughout its rational continuation.

The equality of smooth physical vectors in (13) holds everywhere on
the real compact link space, by continuity and full support of Haar
measure. It therefore holds on the entire homogeneous unit-circle
family. The one-variable identity theorem would equate (18) with a
function holomorphic throughout the punctured complex plane, contrary
to its nonremovable pole at (19). This proves the magnetic assertion in
(3). Together with section 2 it excludes a commuting nonzero real
combination of the two original currents.

The complex family is only a test of a purported identity of physical
vectors. No gauge integration contour or original probability law is
changed.

## 4. Exact centered selfresponse and the full real derivative Gram

The two complete currents separately obey the original coherent
adjoint `T_{Phi_a}^dagger=(-C gamma_0)_{ab}T_{Phi_b}`, as proved in
[the full electric Wronskian theorem, section 2][electric]. The same
adjoint holds for every real combination of them. Use the complete
physical transfer basis and the existing positive transition energy
`E_j=log(lambda_r/lambda_s)` for `lambda_r>lambda_s`. Both thermal
orientations are included. For every such real combination, the exact
centered derivative of (2) is

\[
\boxed{
-\partial_0^c\langle\Phi,\Phi\rangle_t
=\sum_{\lambda_r>\lambda_s}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_j\,\sinh[(N/2-t)E_j]
\langle r|T_\Phi|s\rangle^\dagger
\langle r|T_\Phi|s\rangle.}
\tag{20}
\]

The full spinor inner product in (20) retains all four original output
positions. Equal-energy terms have centered derivative zero and are
included with that exact value. The factor is `sinh E_j`, not a
continuum derivative factor. Both neighboring-time traces are finite,
so the full sums and centered difference are justified exactly as in
[the original spectral theorem, sections 3–4][spectral].

Every nonzero unequal-energy term in (20) is strictly positive for
(1). The sum vanishes exactly when all unequal-energy matrix elements
vanish, equivalently when `T_Phi` commutes with `T`. Sections 2–3 exclude
that case for every nonzero real combination. Polarizing the real
quadratic form proves (4). In particular,

\[
\boxed{
-\partial_0^c\langle\chi^E,\chi^E\rangle_t>0,
\qquad
-\partial_0^c\langle\chi^B,\chi^B\rangle_t>0,
\qquad
-\partial_0^c c_2(t)>0.}
\tag{21}
\]

The last equality uses `c_2=⟨chi,chi⟩_t`; its strictness was already
known for the full current. The new two-current strict determinant is

\[
\boxed{
\bigl[-\partial_0^c\langle\chi^E,\chi^E\rangle_t\bigr]
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
-\bigl[-\partial_0^c\operatorname{Re}
          \langle\chi^E,\chi^B\rangle_t\bigr]^2>0.}
\tag{22}
\]

The pole arguments actually exclude the stronger full-spinor identity

\[
TT_\Phi=e^{\pm E\gamma_0}T_\Phi T
\quad\text{for every finite }E\ge0
\tag{22a}
\]

for every nonzero real combination under discussion. The removal of
common factors merely places this constant spinor matrix on the right
side of the middle-expression identity. It is invertible, with inverse
`exp(∓E gamma_0)`. Multiplication by that inverse preserves the
holomorphy of the Wilson-convolution side and cannot remove the
nonzero vector pole on the other side. The electric and pure magnetic
witnesses therefore apply without any additional assumption on `E`.

The exact equality classification of the complete spectral Wronskian
then gives a strict self-Wronskian for each such real combination.
In the same inherited thermal form, with the original full `gamma_0`
matrix and no new scalar readout notation, this is

\[
\boxed{\begin{aligned}
&\operatorname{Re}\langle\Phi,\gamma_0\Phi\rangle_t\,
 \partial_0^c\operatorname{Re}\langle\Phi,\gamma_0\Phi\rangle_t\\
&\hspace{18pt}
-\langle\Phi,\Phi\rangle_t\,
 \partial_0^c\langle\Phi,\Phi\rangle_t>0.
\end{aligned}}
\tag{22b}
\]

For a complete coherent-adjoint column, its two thermal images give
`Re⟨Phi,gamma_0 Phi⟩_t` exactly as the `c_1` spectral expression,
with coefficient equal to the negative full `gamma_0` quadratic form;
`⟨Phi,Phi⟩_t` gives the `c_2` expression. The imported equality proof
therefore applies directly. The full current is the combination already
covered by the input theorem. The auxiliary selfcorrelations in (22b)
do not replace the original full probe or its Ward mass prescription.

## 5. What this says, and does not say, about the original electric readouts

The unchanged original identities `T_0=gamma_0 chi^E` and
`chi=chi^E+chi^B`, with the exact source normalization, give

\[
\tau_1=\partial_0^c\operatorname{Re}
             \langle\chi^E,\chi^E+\chi^B\rangle_t.
\tag{23}
\]

The complete transition expressions for both original readouts are

\[
\begin{aligned}
\tau_1={}&-\sum_{\lambda_r>\lambda_s}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_j\,\sinh[(N/2-t)E_j]\,
\operatorname{Re}\left[
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle\right],\\
\tau_2={}&\sum_{\lambda_r>\lambda_s}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_j\,\cosh[(N/2-t)E_j]\,
\operatorname{Re}\left[
 \langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right].
\end{aligned}
\tag{24}
\]

These follow by the already established full mixed spectral argument
in [the electric Wronskian theorem][electric]. The physical real part
and both thermal orientations are essential. No original `tau_i` is
replaced by a selfresponse.

Expanding the full current inside the same real form gives the exact
identity

\[
\boxed{
2\tau_1=-\partial_0^c\langle\chi^B,\chi^B\rangle_t
 +\partial_0^c\langle\chi^E,\chi^E\rangle_t
 +\partial_0^c c_2(t).}
\tag{24a}
\]

If `tau_1=0`, equations (21)–(23) imply the exact cancellation and
strict magnetic excess

\[
\boxed{\begin{aligned}
-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t
&=\partial_0^c\langle\chi^E,\chi^E\rangle_t<0,\\
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&=-\partial_0^c\langle\chi^E,\chi^E\rangle_t
  -\partial_0^c c_2(t)
 >-\partial_0^c\langle\chi^E,\chi^E\rangle_t>0.
\end{aligned}}
\tag{25}
\]

At such a point the strictly positive determinant in (22) is exactly

\[
\boxed{
\bigl[-\partial_0^c\langle\chi^E,\chi^E\rangle_t\bigr]
\bigl[-\partial_0^c c_2(t)\bigr]>0.}
\tag{26}
\]

Thus strictness of this actual derivative Gram is compatible with
`tau_1=0`. The second condition `tau_2=0` concerns the different full
spinor-weighted sum in (24); its exclusion is not proved here.

A sufficient actual comparison that would exclude `tau_1=0` is

\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le-\partial_0^c\langle\chi^E,\chi^E\rangle_t.
\tag{27}
\]

Indeed (24a) and (21) give the strict quantitative consequence

\[
\tau_1\le\tfrac12\partial_0^c c_2(t)<0.
\tag{27a}
\]

Equation (27) is a **missing actual-model
estimate**, not a hypothesis established by this packet. The original
periodic spatial and antiperiodic temporal spin boundaries do not
permit replacing it by an unproved electric/magnetic rotation identity.

For the original numerator `P` and determinant `widehat delta`, the
accepted [common-zero theorem][commonzero] already proves

\[
P=\widehat\delta=0\quad\Longleftrightarrow\quad
\tau_1=\tau_2=0.
\tag{28}
\]

This note adds the necessary constraints (25)–(26) to any such zero.
It does not exclude that zero. The existing analytic-order classification
already permits arbitrarily small regular mass residuals near a common
zero when the numerator vanishes to higher order than the determinant;
the new Gram result supplies no such order inequality. An actual
admissible crossing, or sufficiently small original residuals at every
required running-coupling cutoff, remains unproved. B08.3–B08.5 and
the score are unchanged.

## 6. Provenance and verification scope

The adjacent source registry records exact input-tree Git blobs,
SHA-256 digests and byte-exact local copies. A search of the materialized
input found the already proved static electric/magnetic independence,
the strict full-current Wronskian, and an upper mixed-response bound
using the electric commutator trace. It found no explicit theorem
excluding a commuting electric-only or magnetic-only marked current,
or asserting the real derivative Gram (4). The electric extension is
nevertheless an immediate corollary of the earlier pole witness and
is identified as such; the nonflat magnetic witness in section 3 is
the additional calculation.

The adjacent verifier evaluates the four full magnetic clover leaves,
the original adjoint kinetic matrix, the exact full spatial constant-test
identity, the coherent vacuum scalar and full spinor factor, the pole,
the centered thermal weights, and the real Gram/cancellation algebra.
Its finite checks test those stated calculations. They do not evaluate
a compact Wilson integral, replace an arbitrary-cutoff analytic proof,
or certify an unproved tuning comparison. Source-pin checks and
independent reviewer replays are not new scientific calculations.
The primary verifier passes **8 grouped scientific checks**, containing
84 exact assertions. One separate provenance group checks 8 immutable
source files. The 84 assertions, that provenance group and all reviewer
replays are excluded from the primary count of 8.

[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1720a3f3f4ee8fa7eec212b41b415f98b860664a/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md
[independence]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1720a3f3f4ee8fa7eec212b41b415f98b860664a/n1/research/cliff40_20261126/15/b08_local_current_control_20261128/physical_current/conditioning_attempt.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1720a3f3f4ee8fa7eec212b41b415f98b860664a/n1/research/cliff40_20261126/15/b08_critical_control/signal/full_electric_wronskian_control.md
[spectral]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1720a3f3f4ee8fa7eec212b41b415f98b860664a/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/inputs/physical_current_discrete_wronskian.md
[commonzero]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1720a3f3f4ee8fa7eec212b41b415f98b860664a/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md
