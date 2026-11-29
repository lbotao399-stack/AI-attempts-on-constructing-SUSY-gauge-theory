# Opposite complete mass responses at the original separated-current cut

29 November 2026, America/New_York. Human operator: Li Botao.
Derivation: ChatGPT, GPT-6 Astra Pro, `/root`.
Independent analytic checks: `/root/signed_cut_29` and `/root/acceptance_29`.
Original Wilson–Majorana route, Issue 149, task `cliff40-15`.
Input: PR 166, `6e6b8a885167a7d4005d531344b4b8f713c34380`.

## Statement and scope

At every original period `3|N`, `N>=36`, and `t=N/3`, the complete
conditional coefficient `c_2(t;m;U)` has a strictly positive derivative
at zero mass on one explicit original non-Abelian field and a strictly
negative derivative on another. All original colors, four spinor
positions, clover leaves, hopping terms and antiperiodic temporal modes
are included. For `beta>=4`, where the original good-event geometry
`2R+2<N` holds, both fields belong to its interior. Each sign persists on a nonempty open
set with nonzero conditional current determinant.

Arguments `m;U` mean the original Berezin integral divided by its full
oriented Pfaffian at fixed links. The original physical Haar integration
is not replaced by this conditional calculation. In particular these
signs are not signs of the integrated Ward numerator, and this theorem
supplies no completion credit or tuned masses.

The original current and charge conventions are [CW](acceptance/inputs/response/current_and_ward.md),
the original separated readouts are [RC](acceptance/inputs/response/original_condition.md),
and the current kernel's full charge identity is [HC](acceptance/inputs/response/full_spacetime_current_coercivity.md).
No source-dependent modification of the physical integration is made.

## 1. First field: all three magnetic curvatures are nonzero

At every spacetime site set

\[
U_0(x)=I_2,\qquad
U_i(x)=\frac{3I_2+i\sigma_i}{\sqrt{10}},\quad i=1,2,3.
\tag{1}
\]

These are periodic SU(2) links. The fermions retain the original
temporal antiperiodicity. For each spatial plane, compute all four
original ordered clover products

\[
U_iU_jU_i^{-1}U_j^{-1},\quad
U_jU_i^{-1}U_j^{-1}U_i,\quad
U_i^{-1}U_j^{-1}U_iU_j,\quad
U_j^{-1}U_iU_jU_i^{-1}.
\]

One eighth of the sum of each product minus its inverse gives

\[
F_{12}=-\frac{9i}{50}\sigma_3,\qquad
F_{23}=-\frac{9i}{50}\sigma_1,\qquad
F_{31}=-\frac{9i}{50}\sigma_2,\qquad F_{0i}=0.
\tag{2}
\]

Consequently, with the unchanged generators `T_j=-i sigma_j/2`, the
complete source row is

\[
(\gamma(F^1),\gamma(F^2),\gamma(F^3))
=\frac9{25}(\gamma_2\gamma_3,\gamma_3\gamma_1,\gamma_1\gamma_2),
\qquad
\sum_{j=1}^3\gamma(F^j)\gamma(F^j)^\dagger
=\frac{243}{625}I_4.
\tag{3}
\]

The curvature has these values as a consequence of (1); no electric
term in the definition of the current or action is deleted. The gauge
action at these links is `S_W=6N^4/25`, not zero. All three adjoint
colors participate in (3) and in the complete fermion matrix.

For these constant links the full Fourier symbol, before the original
spatial sum is evaluated, is exactly

\[
D_W(m;p)= (m+4)I_{12}
-\frac12\sum_{\mu=0}^3\left[
 e^{ip_\mu}\operatorname{Ad}U_\mu\otimes(I_4-\gamma_\mu)
+e^{-ip_\mu}(\operatorname{Ad}U_\mu)^{-1}
                         \otimes(I_4+\gamma_\mu)\right].
\tag{4}
\]

The tensor order is color followed by the full spinor. Spatial
momenta run through every `2pi n/N`; temporal momenta run through
every `(2n+1)pi/N`. The exact spatial sum in RC's definition of `c_i`
evaluates the convolution kernel at zero spatial momentum. The full
fermion determinant and every other momentum remain in the conditional
normalization; (4) is not replaced by a smaller physical operator.

At zero spatial momentum direct adjoint multiplication gives

\[
\sum_{i=1}^3\left[I_3-
 \frac{\operatorname{Ad}U_i+(\operatorname{Ad}U_i)^{-1}}2\right]
=\frac25I_3,
\tag{5}
\]

and the full source-row identity is

\[
\begin{aligned}
&(\gamma(F^1),\gamma(F^2),\gamma(F^3))D_W(m;p_0,0,0,0)\\
&\quad=
\left[(m+\tfrac75-\cos p_0)I_4
-\frac65\gamma_1\gamma_2\gamma_3+i\gamma_0\sin p_0\right]
(\gamma(F^1),\gamma(F^2),\gamma(F^3)).
\end{aligned}
\tag{6}
\]

For example, the spatial term in (6) follows by multiplying the
complete row by
`sum_i (Ad(U_i)-Ad(U_i)^(-1))/2 tensor gamma_i`; the result is
`-(6/5) gamma_1 gamma_2 gamma_3` times the same complete row.
The temporal gamma matrix commutes with each spatial bivector.
This proves (6) using Clifford multiplication without removing a
spinor position or a color.

The original full charge identity gives

\[
\begin{aligned}
&\sum_{\vec x}\langle\chi(t,\vec x)\chi(0)^T\rangle_{m;U}C\\
&=\frac{243}{625N}\sum_{n=0}^{N-1}
e^{i(2n+1)\pi t/N}
\frac{(m+\tfrac75-\cos\tfrac{(2n+1)\pi}{N})I_4
+\tfrac65\gamma_1\gamma_2\gamma_3
-i\gamma_0\sin\tfrac{(2n+1)\pi}{N}}
{(m+\tfrac75)^2+\tfrac{61}{25}
-2(m+\tfrac75)\cos\tfrac{(2n+1)\pi}{N}}.
\end{aligned}
\tag{7}
\]

Indeed `(gamma_1 gamma_2 gamma_3)^2=-I_4`, it anticommutes with
`gamma_0`, and its Hermitian adjoint is its negative. Multiplying
the numerator in (7) by the bracket in (6) gives the scalar denominator
in (7). The normalization is fixed by (3). The complete Pfaffian
cancels between the conditional numerator and denominator; it has
not been replaced by a selected-color determinant.

Since `ell_2(G)=tr(C gamma_0 G)=tr(gamma_0 G C)`, (7) yields the
complete mass-dependent answer

\[
c_2(t;m;U)=
-\frac{972i}{625N}\sum_{n=0}^{N-1}
\frac{e^{i(2n+1)\pi t/N}\sin\frac{(2n+1)\pi}{N}}
{(m+\tfrac75)^2+\tfrac{61}{25}
-2(m+\tfrac75)\cos\frac{(2n+1)\pi}{N}}.
\tag{8}
\]

This finite sum contains every original temporal mode. At zero mass
its exact value is

\[
\boxed{
c_2(t;0;U)=\frac{486}{875}
\frac{\left(\frac{11-6\sqrt2}{7}\right)^t
     +\left(\frac{11-6\sqrt2}{7}\right)^{N-t}}
 {1+\left(\frac{11-6\sqrt2}{7}\right)^N}>0.}
\tag{9}
\]

To verify the finite sum and its derivative, the exact scalar inverse
in (7) at zero mass is

\[
\frac1N\sum_{n=0}^{N-1}
\frac{e^{i(2n+1)\pi t/N}}
 {\tfrac{22}5-\tfrac{14}5\cos\frac{(2n+1)\pi}{N}}
=\frac5{12\sqrt2}
\frac{\left(\frac{11-6\sqrt2}{7}\right)^t
     -\left(\frac{11-6\sqrt2}{7}\right)^{N-t}}
 {1+\left(\frac{11-6\sqrt2}{7}\right)^N},\quad 0\le t\le N.
\tag{10}
\]

Substitution in the nearest-neighbor recurrence gives the unit source
at `t=0`; the negative image enforces the antiperiodic seam. Its
negative centered time difference, multiplied by `972/625`, is (9).
For masses near zero the decaying root in this recurrence is

\[
\frac{(m+\tfrac75)^2+\tfrac{61}{25}
-\sqrt{[(m+\tfrac75)^2+\tfrac{61}{25}]^2-4(m+\tfrac75)^2}}
 {2(m+\tfrac75)}.
\tag{11}
\]

Its logarithmic mass derivative at zero is `1/(7 sqrt(2))`. The
prefactor in (9) becomes `486/[625(m+7/5)]`. Thus the complete
logarithmic derivative, with both thermal images, is

\[
\begin{aligned}
\frac{\partial_m c_2(t;0;U)}{c_2(t;0;U)}
={}&-\frac57+\frac1{7\sqrt2}
\left[
\frac{t\left(\frac{11-6\sqrt2}{7}\right)^t
 +(N-t)\left(\frac{11-6\sqrt2}{7}\right)^{N-t}}
 {\left(\frac{11-6\sqrt2}{7}\right)^t
 +\left(\frac{11-6\sqrt2}{7}\right)^{N-t}}
-\frac{N\left(\frac{11-6\sqrt2}{7}\right)^N}
 {1+\left(\frac{11-6\sqrt2}{7}\right)^N}
\right].
\end{aligned}
\tag{12}
\]

Here `0<(11-6sqrt(2))/7<1/2`. At `t=N/3`, the first fraction in
brackets is at least `t` and the second is strictly below
`N 2^(-N)<1`. Therefore, for every original `N>=36`,

\[
\boxed{
\partial_m c_2(N/3;0;U)
>\frac{11-5\sqrt2}{7\sqrt2}\,c_2(N/3;0;U)>0.}
\tag{13}
\]

All inequalities are strict rational or radical comparisons;
`11>5sqrt(2)` follows from `121>50`.

## 2. Second field: strictly negative response at the same cut

At every site now take

\[
U_0(x)=I_2,\qquad
U_i(x)=\frac{I_2+i\sigma_i}{\sqrt2},\quad i=1,2,3.
\tag{14}
\]

The same four original clover orders give

\[
F_{12}=-\frac i2\sigma_3,\quad
F_{23}=-\frac i2\sigma_1,\quad
F_{31}=-\frac i2\sigma_2,\quad F_{0i}=0,
\tag{15}
\]

\[
(\gamma(F^1),\gamma(F^2),\gamma(F^3))
=(\gamma_2\gamma_3,\gamma_3\gamma_1,\gamma_1\gamma_2),
\qquad
\sum_j\gamma(F^j)\gamma(F^j)^\dagger=3I_4,
\qquad S_W=6N^4.
\tag{16}
\]

The complete spatial Wilson term in (5) is now `2I_3`. Equation (6)
becomes, in its same full color and spinor spaces,

\[
\begin{aligned}
&(\gamma(F^1),\gamma(F^2),\gamma(F^3))D_W(m;p_0,0,0,0)\\
&=\left[(m+3-\cos p_0)I_4
-2\gamma_1\gamma_2\gamma_3+i\gamma_0\sin p_0\right]
(\gamma(F^1),\gamma(F^2),\gamma(F^3)).
\end{aligned}
\tag{17}
\]

The full mass-dependent separated coefficient and its value at zero
are exactly

\[
c_2(t;m;U)=-\frac{12i}{N}\sum_{n=0}^{N-1}
\frac{e^{i(2n+1)\pi t/N}\sin\frac{(2n+1)\pi}{N}}
 {(m+3)^2+5-2(m+3)\cos\frac{(2n+1)\pi}{N}},
\tag{18}
\]

\[
\boxed{
c_2(t;0;U)=2\,
\frac{\left(\frac{7-2\sqrt{10}}3\right)^t
     +\left(\frac{7-2\sqrt{10}}3\right)^{N-t}}
 {1+\left(\frac{7-2\sqrt{10}}3\right)^N}>0.}
\tag{19}
\]

The scalar inverse underlying (18) is

\[
\frac1N\sum_{n=0}^{N-1}
\frac{e^{i(2n+1)\pi t/N}}{14-6\cos\frac{(2n+1)\pi}{N}}
=\frac1{4\sqrt{10}}
\frac{\left(\frac{7-2\sqrt{10}}3\right)^t
     -\left(\frac{7-2\sqrt{10}}3\right)^{N-t}}
 {1+\left(\frac{7-2\sqrt{10}}3\right)^N},\quad 0\le t\le N.
\tag{20}
\]

For mass near zero its decaying root is

\[
\frac{(m+3)^2+5-\sqrt{[(m+3)^2+5]^2-4(m+3)^2}}
 {2(m+3)},
\tag{21}
\]

whose logarithmic derivative is `-1/(3 sqrt(10))` at zero. The
prefactor `2` in (19) becomes `6/(m+3)`. Hence

\[
\begin{aligned}
\frac{\partial_m c_2(t;0;U)}{c_2(t;0;U)}
={}&-\frac13-\frac1{3\sqrt{10}}
\left[
\frac{t\left(\frac{7-2\sqrt{10}}3\right)^t
 +(N-t)\left(\frac{7-2\sqrt{10}}3\right)^{N-t}}
 {\left(\frac{7-2\sqrt{10}}3\right)^t
 +\left(\frac{7-2\sqrt{10}}3\right)^{N-t}}
-\frac{N\left(\frac{7-2\sqrt{10}}3\right)^N}
 {1+\left(\frac{7-2\sqrt{10}}3\right)^N}
\right].
\end{aligned}
\tag{22}
\]

Now `0<(7-2sqrt(10))/3<1/2`. The bracket is strictly greater than
`t-1>=11` at the original cut. Therefore

\[
\boxed{
\partial_m c_2(N/3;0;U)
<-\frac{\sqrt{10}+11}{3\sqrt{10}}\,
c_2(N/3;0;U)<0.}
\tag{23}
\]

Equations (13) and (23) are statements at the same bare mass inside
the original cap and the same original time cut, on two actual fields.

## 3. Both fields lie in the original good event

Use exactly the coefficient-uniform event `G` of
[the historical local-gauge theorem, section 1](acceptance/inputs/response/historical_local_gauge_marginal.md)
and [the signed current theorem, section 2](acceptance/inputs/good_event/signed_mass_full_current.md).
Its definitions are retained:

\[
c_{26}=\frac1{335542704525\,2^{254056}},\qquad
u=c_{26}g^2,\qquad R=\lceil u^{-1/2}\rceil,\qquad \beta=4/g^2\ge4.
\tag{24}
\]

Each translated box with `2R` vertices per direction is tiled into
`R^4` cubes having two vertices per direction. Fewer than
`R^4/1016064` of these cubes may have free-boundary covariant
energy at most `14u`. This is the actual occupancy event; a global
Dirac gap alone is not its definition. The event is used only when
its original geometric condition `2R+2<N` holds.

The cube form is the unchanged one half of the sum of squared
covariant differences over its internal positive edges. With all
three colors, its spatial part has 24 dimensions and its full
four-dimensional part has 48. The independent exact verifiers in
[the signed-cut audit](signed_cut/README.md) and
[the good-event audit](acceptance/good_event_and_density_review.md)
construct every edge of these matrices from the actual adjoint
links. They obtain the following full characteristic polynomials
for the spatial matrices, using a spectral parameter only for this
algebraic calculation:

For (1), the characteristic polynomial of ten times the spatial
cube matrix is

\[
(z-21)^2(z-19)^3(z-18)(z-12)(z-11)^3(z-9)^2
(z^2-39z+272)^3(z^2-21z+2)^3.
\tag{25}
\]

For (14), the characteristic polynomial of twice that matrix is

\[
(z-5)^2(z-4)(z-3)^6(z-2)(z-1)^2
(z^2-7z+8)^3(z^2-5z+2)^3.
\tag{26}
\]

The full temporal two-vertex energy adds either zero or one to
each spatial eigenvalue. Both lists are retained, giving all 48
eigenvalues; the four original spinor positions give identical
complete copies. A temporal seam within a local cube changes vertex
signs and leaves this entire spectrum unchanged. Consequently the
exact least full-cube eigenvalues are respectively

\[
\frac{21-\sqrt{433}}{20}>\frac1{200},\qquad
\frac{5-\sqrt{17}}4>\frac15.
\tag{27}
\]

The first strict rational comparison follows from
`433<(209/10)^2`; the second follows from `17<(21/5)^2`.
Since

\[
14u\le14c_{26}<2^{-254056}<\frac1{200},
\tag{28}
\]

no cube of either field is rare. Every translated tiling satisfies
the original event. At each fixed finite period the strict margins
persist in a nonempty open neighborhood of each field.

The signed-current theorem then also gives
`Re D_W(0)>u I` and the positive original Pfaffian orientation on
these neighborhoods. Independently of the large-box geometry,
the positive local cube bounds imply invertibility at zero on the
full finite periodic lattice: zero global covariant energy would
vanish on every cube, contradicting (27). The positive mass path
fixes the original Pfaffian sign. Thus all conditional calculations
above are defined already at every original `N>=36`.

For example, on the signed theorem's unit-coupling tail
`g_N^2=1/log N`, `3|N`, `N>=c_26^(-2)`, the full original event
and all of that theorem's quantitative hypotheses are satisfied.
No such large-box assertion is made at `N=36`; the exact identities
(8)–(23) themselves do hold there.

## 4. Nonzero conditional determinants occur with both response signs

At the exact fields (1) and (14), the electric curvature vanishes,
so the original `T_0` and both `tau_i` vanish. Therefore their
conditional determinant is zero. This degeneracy is explicit and
is not presented as a tuned mass or a mass-readout example.

Nevertheless the signs are not confined to this degenerate set.
The unnormalized conditional two-current amplitudes are real
analytic functions of all original compact links, as follows
directly from their complete polynomial Berezin integrals. Their
scalar reality follows from the inherited Majorana congruence in
[HC, equation (8)](acceptance/inputs/response/full_spacetime_current_coercivity.md)
and its explicit Clifford calculation in
[the pure-electric witness, section 3](acceptance/inputs/response/admissible_pure_electric_currents.md):
`(gamma_5 C) D_W^* (gamma_5 C)^(-1)=D_W`, with the same conjugation
for each full curvature row and `gamma_0`. It makes the traces in
both original `ell_i` real at every invertible real-mass field,
not only at the two constant fields. The full polynomial minors
inherit this reality. Their
determinant `hat delta` is real analytic on the connected product
of the original SU(2) link groups. The already proved
[pure-electric witness, section 5, equation (23)](acceptance/inputs/response/admissible_pure_electric_currents.md)
has a nonzero conditional determinant at mass zero for every
admitted odd or even period. Therefore this analytic determinant
is not identically zero, and its zero set has empty interior.

The entire Pfaffian, `c_2`, its complete mass derivative, and the
finite set of cube eigenvalue inequalities are continuous at our
two fields. Their strict positivity, opposite derivative signs,
and, where defined, membership in `G` persist on open
neighborhoods. The analytic determinant cannot vanish throughout
either neighborhood. Hence each contains a nonempty open set with

\[
\delta_N(0;U)\ne0,\qquad c_2(N/3;0;U)>0,
\tag{29}
\]

and respectively the strictly positive or strictly negative complete
mass response. These sets have positive Haar measure. This is an
existence statement for conditional regular fields; it does not
identify a gauge-integrated regular mass or a physical residual.

## 5. Complete response and the remaining physical estimate

The mass derivative used throughout is the original connected
four-gluino response, with
`Sigma=(1/2) sum_x lambda_x^T C lambda_x`. Thus, before applying
the original trace and spatial sum,

\[
\partial_m\langle\chi(x)\chi(0)^T\rangle_{m;U}
=-\langle\chi(x)\chi(0)^T\Sigma\rangle_{m;U}
+\langle\chi(x)\chi(0)^T\rangle_{m;U}\langle\Sigma\rangle_{m;U}.
\tag{30}
\]

The full Wick contraction in (30) is the derivative of the entire
inverse, `partial_m D_W^(-1)=-D_W^(-2)`. The contraction joining
the two mass-source legs retains its cancellation with the full
conditional partition derivative. No canonical-row derivative
or color-sector determinant is separately discarded.

After gauge integration, the original normalized response is
still (RC 3.1). Expressing it conditionally adds the covariance
with the full oriented-Pfaffian mass score; it is not the gauge
average of (30) alone. The explicit complete formula, including
the current and electric-current columns, the explicit bare-mass
derivative term in the integrated Ward identity, and the four- and
six-gluino breaking response, is in
[the response audit](mass_response/complete_integrated_mass_response.md).
Across a fermion-kernel stratum only its complete polynomial
combination is used.

The two fields prove that the local good-event inequalities and
full-current coercivity do not yield a uniform conditional sign
even for the actual scalar coefficient at `t=N/3`. Consequently a
source-absorption proof of a signed mass response cannot assume
that sign as its good-event premise. They do not establish the
sign of the integrated derivative, the derivative of the Cramer
readout, or a sign of its numerator.

The original integrated relations remain

\[
\frac{P}{Z_N^2}
=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2,
\qquad
\delta=c_1\tau_2-c_2\tau_1,
\qquad \mathfrak m_N=\frac{P}{Z_N^2\delta}.
\tag{31}
\]

Each factor in a product in (31) has its own complete gauge
integration. No sign for (31), no admissible tuned sequence, and
no bound proving `N mathfrak m_N(m_N)->0` is obtained here.
The input score remains `1011/25=40.44`; the scoring ledger is
unchanged.
