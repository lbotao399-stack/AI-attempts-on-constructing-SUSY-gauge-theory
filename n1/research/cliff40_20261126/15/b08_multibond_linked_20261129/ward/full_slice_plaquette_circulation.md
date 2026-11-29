# The actual linked force assembled over the full spatial slice

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/multibond_ward.
Task cliff40-15, Issue 149, original Wilson--Majorana B08.3.
Input PR 214: 5be18345136d54ed9076afb64c3822e7cf10fec5,
tree ec43d70fa22ba1d915efc63eeb0789fd67850b37.
The independent PR 213 mass lane is not used or changed.

The result below is an exact full-integral reduction of the whole linked
mark in PR 214 equation (9). It assembles the matched force over every
positive spatial bond and then over all four edges of every spatial
plaquette. The two endpoint sources become an explicit sum and difference
in the coefficient of the joint gauge/four-gluino force. This calculation
keeps that force, the long-curvature terms and the magnetic completion in
one signed physical identity. It does not prove a small relative bound.

The paired force is not a covariant gauge-gradient in general. An exact
assignment on every admitted original lattice makes its variation of the
full spatial Wilson action nonzero. This rules out a proposed exact Gauss
Ward cancellation of this field, not an estimate after the full physical
integration. The inherited source matching and selected-bond integration
are used without reproving either.

## 1. Original source, complete family and inherited identity

Retain
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta\ge4,\qquad\beta_N=4\log N.
\tag{1}
\]

All brackets below are the original oriented Haar--Berezin integral with
the full Wilson--Majorana action. U,W,V, the positive bond e=(x,i), the
generators T_j, derivatives L_e^k and R_e^k, canonical source map,
Clifford matrices, original source orders and readout have their meanings
in [1--3]. The spinor b is not a bond. All original spinor outputs are
retained. Every temporal path written through U,W,V has its full temporal
link continuation listed in [2, section 1]. In particular no temporal
holonomy or fermionic boundary sign is changed.

At x+e_i the incoming term uses the same positive bond e. Its right
derivative satisfies
\[
R_e^k=\sum_\ell\operatorname{Ad}(W_e)^{\ell k}L_e^\ell.
\tag{2}
\]
Transport both its source color and derivative color to x before adding
the outgoing term. For every original spinor position b and color k,
the entire coefficient of that common left derivative is
\[
\begin{aligned}
&\sum_j\operatorname{tr}_{\mathbf2}
 [T_j(T_kW_eU_e^{-1}-V_eW_e^{-1}T_k)]\lambda_b^j(x)\\
&+\sum_j\operatorname{tr}_{\mathbf2}
 [T_j(W_eU_e^{-1}T_k-T_kV_eW_e^{-1})]
 (\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j\\
={}&-\frac14\operatorname{tr}_{\mathbf2}
 (W_eU_e^{-1}-V_eW_e^{-1})
 [\lambda_b^k(x)+(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^k]\\
&+\frac12\sum_{j,\ell}\epsilon_{jk\ell}
 \operatorname{tr}_{\mathbf2}
 [T_\ell(W_eU_e^{-1}+V_eW_e^{-1})]
 [\lambda_b^j(x)-(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j].
\end{aligned}
\tag{3}
\]

To check the signs, use the original fundamental identity
T_j T_k=-delta_jk I/4+sum_ell epsilon_jkell T_ell/2.
Cyclicity of the two-by-two color trace gives the opposite epsilon
coefficient for the incoming derivative. The scalar trace difference
has the same sign in the two orientations. This calculation permutes
neither odd source nor fermion-density order.

Thus the endpoint difference is present also in the joint force
coefficient. A replacement of that difference by zero discards the
second line of the right side of (3). Replacing the endpoint sum by a
single endpoint discards the first line's other independent field.

## 2. Equality for the entire linked mark after all integrations

Start from [2, equations (6)--(7)] and [1, equation (9)]. Those already
prove the source matching and completion by the full current. The entire
original ordered correlation with the linked source at time t is exactly
the following single sum; the opposite source remains the full chi(0):
\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\langle\chi_a(t,x)\chi(0)^T\rangle_m\\
&+\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \Bigg\langle\Bigg\{
 \operatorname{tr}_{\mathbf2}(T_jV_eU_e^{-1})\lambda_b^j(x)
 +\operatorname{tr}_{\mathbf2}
 (T_jW_eU_e^{-1}V_eW_e^{-1})
 (\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j
 \Bigg\}\\
&\qquad\times\left[1-2\frac{I_2(\beta)}{I_1(\beta)}\beta
 \int_0^1s^3
 e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
 (W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]\chi(0)^T\Bigg\rangle_m\\
&+2\frac{I_2(\beta)}{I_1(\beta)}
 \sum_{x,i,k}(\gamma_0\gamma_i)_{ab}
 \Bigg\langle\left[\int_0^1s^2
 e^{-\frac\beta2(1-s)\operatorname{tr}_{\mathbf2}
 (W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]\\
&\qquad\times\Bigg\{
 -\frac14\operatorname{tr}_{\mathbf2}
 (W_eU_e^{-1}-V_eW_e^{-1})
 [\lambda_b^k(x)+(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^k]\\
&\qquad\qquad+\frac12\sum_{j,\ell}\epsilon_{jk\ell}
 \operatorname{tr}_{\mathbf2}
 [T_\ell(W_eU_e^{-1}+V_eW_e^{-1})]
 [\lambda_b^j(x)-(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j]
 \Bigg\}\\
&\qquad\times\left[
 \beta L_e^k\sum_{p\ \mathrm{spatial}}
 \left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
 +\frac12\lambda^TC(L_e^kD_W(m))\lambda
 \right]\chi(0)^T\Bigg\rangle_m .
\end{aligned}
\tag{4}
\]

The first line has the same complete spatial sum as the marked operator;
as usual [2, section 6], translation invariance relates it to the point
probe using the original factor 1/N^3. The first line of (4) is the
complete chi^E+chi^B, not its magnetic part alone. Combining its electric
part with the adjacent subtractions in the inherited native identity
gives exactly the magnetic complement and the two terms of [1,(9)].
Thus (4) is a representation of that whole linked mark. No part of (4)
is estimated separately here.

Equation (4) follows by a finite reindexing and the exact identity (3)
inside the already matched full integral. It consequently holds after
all remaining gauge integrations, including those on other bonds and
both thermal arcs. The scalar s integrals evaluate functions at the
same beta; they are not a coupling average. At zero adjacent trace their
values remain the inherited 1/3 and 1/4 before the displayed beta factor.

The last bracket in (4) is a single even source factor. Its first term
gives the complete two-gluino pairing with the opposite current; its
second gives the complete four-gluino pairing. The full Wilson bilinear
contains both hopping directions. Its complete source map is not a
product of separately mapped fields. Moving this even bracket past the
opposite odd source does not change the sign; no odd sources are moved
past each other. No Pfaffian is divided out, including at kernel strata.

## 3. All four spatial plaquette edges before any absolute value

For the original positively oriented spatial plaquette based at x in
directions i<j, write its full ordered word
\[
W_p=W_{x,i}W_{x+e_i,j}W_{x+e_j,i}^{-1}W_{x,j}^{-1}.
\tag{5}
\]
Its four contributions to the force in (4) are exactly
\[
\begin{aligned}
L_{(x,i)}^k\operatorname{tr}_{\mathbf2}W_p
 &=\operatorname{tr}_{\mathbf2}(T_kW_p),\\
L_{(x+e_i,j)}^k\operatorname{tr}_{\mathbf2}W_p
 &=\operatorname{tr}_{\mathbf2}
 [(W_{x,i}T_kW_{x,i}^{-1})W_p],\\
L_{(x+e_j,i)}^k\operatorname{tr}_{\mathbf2}W_p
 &=-\operatorname{tr}_{\mathbf2}
 [(W_{x,i}W_{x+e_i,j}W_{x+e_j,i}^{-1}
 T_kW_{x+e_j,i}W_{x+e_i,j}^{-1}W_{x,i}^{-1})W_p],\\
L_{(x,j)}^k\operatorname{tr}_{\mathbf2}W_p
 &=-\operatorname{tr}_{\mathbf2}(T_kW_p).
\end{aligned}
\tag{6}
\]

Each line is multiplied by its own full temporal scalar integral,
Clifford factor and paired endpoint coefficient (3), evaluated at its
displayed positive bond. The last sign is obtained by color-trace
cyclicity only, not by moving any fermionic matrix in the physical trace.

In the full spatial-force part of (4), replace the sum over a bond's four
incident plaquettes by the sum over spatial plaquettes of these four
displayed terms. The coefficient is minus beta/2 from differentiating
the action and the common plus 2 I_2/I_1 from (4). Thus every plaquette's
four-edge contribution has the common factor
\[
-\beta\frac{I_2(\beta)}{I_1(\beta)},
\tag{7}
\]
with the scalar integral and coefficient (3) still evaluated separately
at each edge. This combines complementary directions around the
plaquette before any estimate. The two inverse edges are essential.

Keep simultaneously the fermion part of the same last bracket in (4),
whose coefficient after its factor one half is
\[
\frac{I_2(\beta)}{I_1(\beta)}
\sum_{x,i,k}(\gamma_0\gamma_i)_{ab}
\left\langle
\left[\int_0^1s^2e^{-\frac\beta2(1-s)
\operatorname{tr}_{\mathbf2}(W_eU_e^{-1}+V_eW_e^{-1})}\,ds\right]
\left[\text{entire right side of (3)}\right]
\lambda^TC(L_e^kD_W(m))\lambda\,\chi(0)^T
\right\rangle_m.
\tag{8}
\]

The displayed reference to (3) repeats exactly that coefficient without
defining a new field or force. The spatial plaquette sum (6)--(7), the
four-gluino source (8), and the first two terms of (4) remain one signed
identity. Since each is a finite sum of smooth compact-link integrands
with finite Berezin degree, this regrouping commutes with all remaining
integrations. It uses neither a probability law for the signed
functional nor a conditional domination estimate.

## 4. Exact limitation of a proposed gauge-gradient cancellation

An infinitesimal gauge transformation changes a link by its endpoint
generator times that link minus that link times its other endpoint
generator. Substituting those endpoint increments into the four lines
of (6) cancels the two intermediate endpoints and leaves the commutator
of the plaquette with the generator at its base. Its color trace is
zero. This is the valid multi-bond gauge cancellation.

The actual field in (4) fails this necessary condition. Fix any positive
spatial bond e=(x,i), choose a distinct spatial direction j, and use
\[
\begin{gathered}
W_{x,i}=I,\qquad W_{x+e_j,i}=-i\sigma_3,\qquad
\text{every other central spatial link }W=I,\\
U_e=W_e,\qquad V_e=-W_e,\qquad
U_f=V_f=W_f\quad\text{on every other spatial bond }f.
\end{gathered}
\tag{9}
\]
The f in (9) only ranges over the other original bonds. No physical
field or mode is removed. For every admitted N the four plaquettes
incident on e are distinct, including when x crosses a periodic seam.
One of those plaquettes has ordered product i sigma_3 when based in the
ordered directions (i,j); the other three incident traces have product I.
If j<i, its canonically oriented product is -i sigma_3 and e is an
inverse edge, so both signs reverse and the same derivative results.
The temporal data are allowed independent adjacent configurations.

Every paired force coefficient on a bond other than e is zero. On e,
\[
\begin{aligned}
W_eU_e^{-1}&=I,&V_eW_e^{-1}&=-I,\\
\int_0^1s^2e^{-\frac\beta2(1-s)
\operatorname{tr}_{\mathbf2}(I-I)}\,ds&=\frac13,\\
\text{right side of (3)}
&=-[\lambda_b^k(x)+\lambda_b^k(x+e_i)] .
\end{aligned}
\tag{10}
\]

The corresponding infinitesimal variation of the complete spatial
Wilson action, including the factor 2 I_2/I_1 in the actual force,
is nonzero. Choose the orientation of the one nontrivial incident
plaquette so that its derivative is the first line of (6). Then
\[
\begin{aligned}
\beta L_e^k\sum_{p\ \mathrm{spatial}}
 \left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
 &=-\frac\beta2\operatorname{tr}_{\mathbf2}(T_k i\sigma_3)
 =-\frac\beta2\delta_{k3},\\
2\frac{I_2(\beta)}{I_1(\beta)}\frac13
\sum_k(\gamma_0\gamma_i)_{ab}
[-\lambda_b^k(x)-\lambda_b^k(x+e_i)]
\left(-\frac\beta2\delta_{k3}\right)
&=\frac{\beta I_2(\beta)}{3I_1(\beta)}
(\gamma_0\gamma_i)_{ab}
[\lambda_b^3(x)+\lambda_b^3(x+e_i)]\ne0.
\end{aligned}
\tag{11}
\]

The last statement is nonvanishing as a polynomial in the two original
independent endpoint gluinos; gamma_0 gamma_i is invertible and I_2/I_1
is positive. Equation (11) concerns the full spatial action's variation,
not an individual unassembled staple. A gauge-gradient would make this
variation identically zero. Therefore the actual paired force field
cannot be replaced by a pure gauge-gradient and eliminated by the Gauss
identity on the original family.

This is not a sign or lower bound for the physical correlation in (4).
The other gauge integrations, the joint four-gluino term, the opposite
current, and the long/magnetic terms can still cancel. The polynomial
coefficient test does not select a physical color sector or omit any
field from the integral.

## 5. Simultaneous fermionic gauge changes and their contacts

A genuine local gauge transformation at the central site changes both
its incident spatial links and its temporal links, together with the
complete adjoint gluino. The full Wilson action and full Majorana action
are separately invariant under this simultaneous change. A spatial
gauge-gradient subtraction by itself is not that change: it leaves the
adjacent temporal plaquette variations and temporal Majorana hopping
variations to be retained in the full identity.

For a field-dependent gauge parameter, differentiation of that parameter
must also be retained in the Haar and Berezin divergences. At the level
of adjoint color coefficients, the contraction of a covariant product's
full gauge derivative is a contraction of an antisymmetric structure
constant on equal indices and is zero. Its two color contributions need
not be zero separately. For the color rotation that occurs in the
second term of (3), the exact adjoint algebra is
\[
\begin{aligned}
\sum_{k,j,\ell,n}\epsilon_{kj\ell}\epsilon_{kn\ell}
\operatorname{tr}_{\mathbf2}
 [T_j(W_eU_e^{-1}+V_eW_e^{-1})]\lambda_b^n(x)
 &=+2\sum_j\operatorname{tr}_{\mathbf2}
 [T_j(W_eU_e^{-1}+V_eW_e^{-1})]\lambda_b^j(x),\\
\sum_{k,j,\ell,n}\epsilon_{kj\ell}\epsilon_{knj}
\operatorname{tr}_{\mathbf2}
 [T_n(W_eU_e^{-1}+V_eW_e^{-1})]\lambda_b^\ell(x)
 &=-2\sum_j\operatorname{tr}_{\mathbf2}
 [T_j(W_eU_e^{-1}+V_eW_e^{-1})]\lambda_b^j(x).
\end{aligned}
\tag{12}
\]

These are respectively the fermion-color and curvature-color pieces of
the full gauge derivative of that adjoint-covariant product. Their sum
is zero, while neither is zero separately. This checks the color algebra;
it does not identify the actual flow (3) with a gauge transformation or
assert a new full Haar--Berezin change-of-variables theorem for an odd
field-dependent parameter. No such replacement is used in (4).
The scalar temporal trace
factors are invariant under that full local gauge transformation. For
the endpoint transport the full derivative additionally includes the
link and endpoint variations, as already retained in [1,(5)--(7)].

Consequently the inherited four-dimensional Ward cancellation cannot be
applied to (4) by freezing its temporal-curvature-dependent coefficient.
A non-gauge simultaneous fermion change could still produce a useful
identity, but no such cancellation of the complete right side of (4)
has been proved here. The explicit temporal force and parameter/source
contacts are part of that remaining task. No inverse Dirac matrix or
change of physical field space is introduced to force such a solution.

## 6. The exact original denominator and remaining estimate

Apply the original reflected readout and the complete source-sewing
theorem to the entire right side of (4), after the regrouping (6)--(8).
The opposite source placement obeys the same identity in its original
transposed position, without exchanging odd currents. Average the two
conjugate placements with their original factor one half. The resulting
signed pairing uses precisely the original two powers
T^((t-2)/2) and T^((N-t-2)/2). Its denominator is
\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2.
\tag{13}
\]

All electric/magnetic interference remains in (13) and in the opposite
current in (4). The complete Pfaffian/source polynomial is integrated
with its original signs. Equations (4) and (6)--(8) therefore identify
one fully integrated current-relative circulation/force expression for
the entire linked mark at beta_N=4 log N. They do not estimate it.

In particular no inequality for that whole expression is obtained from
the already controlled scalar subtraction 0<1-I_2/I_1<3/(8 log N).
The plaquette circulation coefficient in (7) contains beta rather than
a proved small coefficient. The four-gluino source in (8) is signed.
The zero-variation condition needed for an exact gauge-gradient removal
fails by (11), and the simultaneous fermion route retains the contacts
and temporal terms just described.

No endpoint sign, physical numerator orientation, admissible mass,
controlled N-scaled residual, or new scored leaf follows. The score,
ledger and criteria stay unchanged. No full interacting N=36 integral
was executed. Finite exact checks below verify their explicit algebra
and geometric support only; they do not certify the open estimate.

## Inputs and finite checks

All input paths are at the PR 214 commit above, under
n1/research/cliff40_20261126/15 unless otherwise indicated.

1. b08_linked_native_20261129/orientation/complementary_orientation_current_completion.md:
   equations (3)--(12), especially the entire linked mark (9).
2. b08_native_transport_20261129/physical/native_signed_force_pairing.md:
   inherited source-force matching, both full-source orientations,
   support separation and actual-cut sewing.
3. b08_ordered_current_20261129/physical/inputs/current_and_ward.md:
   original action, Wilson derivative, source and readout conventions.
4. b08_weighted_current_20261129/ward/complete_defect_cancellation.md:
   inherited full unweighted Ward cancellation and its precise boundary.

The companion verifier checks the paired coefficients with transported
incoming derivatives, all four ordered plaquette variations and their
gauge-gradient cancellation, the admitted-period action-variation
witness, and the separate nonzero parameter-derivative contacts in (12).
It does not rerun source matching or selected-bond integration.

Signed: ChatGPT, GPT-6 Astra Pro, /root/multibond_ward.
