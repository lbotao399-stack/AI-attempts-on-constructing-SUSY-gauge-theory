# Joint density-contact Ward identity at the original physical cut

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/joint_density_ward`.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR 217, `0526b68bcbda5f14e04fa2bf17830ec7f1f7c818`,
tree `719fcfb630dc29118ee95f2e5df4770c7e7a2876`.
The independent mass lane PR 218 at
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3` is not imported or modified.

The two ordered boundary-source density contacts are the two coherent
parts of one original spatial Wilson equation-of-motion source. Their
complete physical pairing can therefore be replaced by an exact
covariant temporal source difference, with the magnetic complement
kept in the same signed Ward identity. This does not translate the
entire marked current, commute a source through a thermal arc, or
prove the missing relative estimate.

## 1. Original full density and inverse-free source equations

Retain the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]

The original canonical column `c` contains all `6N^3` annihilation
operators; `(c^dagger)^T` is the corresponding complete creator
column. No occupation is removed. The matrices in the full density
are the inherited ones [1, equations (1), (5)]:

\[
\begin{aligned}
B_m&=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\\
A_{\mathrm{can}}
&=\frac{\mathrm i}{2}\sum_{i=1}^3
(\epsilon\sigma_i)(T_i-T_i^\dagger),\\
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}
\det B_m\,\Gamma(B_m^{-1})
e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2}.
\end{aligned}
\tag{2}
\]

Here `T_i` is the full spatial adjoint transport, distinct from the
color generator `T_j` in a fundamental trace below. The spatial
transport matrices are real unitary, so `B_m^T=B_m`. Their symmetric
sum commutes with the spinor matrix `epsilon`; `A_can^T=-A_can`.
The density is positive and invertible at each finite original
regulator, including configurations on singular strata of the
many-time Pfaffian.

The complete Gaussian conjugation identities imply

\[
\begin{aligned}
F_m^{\mathrm{can}}c
&=B_m cF_m^{\mathrm{can}}
+A_{\mathrm{can}}^\dagger F_m^{\mathrm{can}}(c^\dagger)^T,\\
(c^\dagger)^TF_m^{\mathrm{can}}
&=B_m^T F_m^{\mathrm{can}}(c^\dagger)^T
-A_{\mathrm{can}}cF_m^{\mathrm{can}}.
\end{aligned}
\tag{3}
\]

For completeness, the lower row of the original conjugation matrix
in [1, (5)] is

\[
F_m^{\mathrm{can}}(c^\dagger)^T
=B_m^{-T}\bigl(A_{\mathrm{can}}c+(c^\dagger)^T\bigr)
F_m^{\mathrm{can}}.
\]

Multiplication by `B_m^T` proves the second line of (3). The upper
row is

\[
F_m^{\mathrm{can}}c
=B_m cF_m^{\mathrm{can}}
+A_{\mathrm{can}}^\dagger B_m^{-T}
\bigl(A_{\mathrm{can}}c+(c^\dagger)^T\bigr)F_m^{\mathrm{can}}.
\]

Substituting the entire lower row gives the first line of (3).
Thus the inverse matrix has disappeared from both final equations;
the spatial endpoint transports remain local and in their original
order. Scalar spatial weight `v` commutes with every canonical row.
Consequently the two required density contacts satisfy jointly

\[
\boxed{\begin{aligned}
[c,vF_m^{\mathrm{can}}]
&=-(B_m-I)c\,vF_m^{\mathrm{can}}
-A_{\mathrm{can}}^\dagger vF_m^{\mathrm{can}}(c^\dagger)^T,\\
[vF_m^{\mathrm{can}},(c^\dagger)^T]
&=A_{\mathrm{can}}c\,vF_m^{\mathrm{can}}
-(B_m^T-I)vF_m^{\mathrm{can}}(c^\dagger)^T.
\end{aligned}}
\tag{4}
\]

These are ordinary commutators with the even full density. The
annihilator and creator equations have different pairing signs.
They are not replaced by an annihilator estimate or by a pointwise
product of separately normalized source fields.

## 2. Complete four-spinor form and the fixed Clifford frame

The original source dictionary is
`psi=v`, `bar(psi)=u^T epsilon`, hence
`lambda=(epsilon bar(psi)^T,psi)^T`. Its source map is exactly
`F_m^can[psi]=cF_m^can` and
`F_m^can[bar(psi)]=F_m^can c^dagger` [1, (18); 2, (8)].
Here the coherent variable named `v` in that dictionary is distinct
from the scalar spatial weight `v(U)` used in (4).

We use precisely the original temporal-diagonal frame, verified in
[3, equation (5a)]; it is not combined with the later transformed
coherent embedding. In particular,

\[
\epsilon A_{\mathrm{can}}
=-\frac{\mathrm i}{2}\sum_i\sigma_i(T_i-T_i^\dagger),
\qquad
A_{\mathrm{can}}^\dagger\epsilon
=\frac{\mathrm i}{2}\sum_i\sigma_i(T_i-T_i^\dagger).
\tag{5}
\]

Equation (5), `epsilon^2=-I`, `B_m^T=B_m` and the exact original
`gamma_i` therefore assemble (4) into the full spinor source identity

\[
\boxed{
\begin{pmatrix}
\epsilon[vF_m^{\mathrm{can}},(c^\dagger)^T]\\
[c,vF_m^{\mathrm{can}}]
\end{pmatrix}_{\!a}
=-vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m-I+\frac12\sum_{i=1}^3
\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)_a
\right].
}
\tag{6}
\]

On the right `B_m` acts identically on the two original coherent
spinor blocks. Every spinor output `a`, original site and adjoint
color is retained. Equation (6) is the original four-spinor
assembly, rather than an independently chosen sum of a canonical
row and its adjoint. It is valid before gauge integration at every
original gauge configuration.

## 3. The joint contacts and magnetic complement

Use the inherited three spatial configurations `U,W,V` at the
original marked times `t-1,t,t+1`, all represented in the common
temporal frame of the middle slice. The original outgoing bond is
`e=(x,i)` and incoming bond is `b=(x-e_i,i)`; a spinor subscript
`b` retains its separate original meaning. In the ungauge-fixed
integral these kernel variables mean exactly

\[
\begin{aligned}
U_e&=U_0(x,t-1)^{-1}U_i(x,t-1)U_0(x+e_i,t-1),\\
W_e&=U_i(x,t),\\
V_e&=U_0(x,t)U_i(x,t+1)U_0(x+e_i,t)^{-1},
\end{aligned}
\]

and the same formulas with `x` replaced by `x-e_i` define the
incoming bond. Each displayed spatial link therefore has its two
endpoint frames at time `t`. Its difference with `W` is covariant
under the same two central-slice endpoint transformations. The
outgoing product and the oppositely ordered incoming product both
return to `(x,t)` before the color trace. Equivalently one may use
the inherited temporal-gauge sewing [2, Section 5], which sets the
links within this strip to the identity while retaining and
integrating the temporal holonomy. Neither description removes that
holonomy or the fermion seam sign. The entire linked coefficient
is still a function only of the original gauge links.

The kernel of the two contact terms in PR 217 [4, (6)--(7)], with
their unchanged `-1/2` and Clifford contraction, is obtained by
substituting (6). Joined to the complete magnetic complement, it is
exactly

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}(U,V)\\
&+\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(vF_m^{\mathrm{can}})(U)^{1/2}
\int\!\mathrm dW\,K(U,W)\\
&\quad\times\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)
\Bigr\}\Bigr]\\
&\quad\times v(W)F_m^{\mathrm{can}}\!\left[
\left(\left[B_m-I+\frac12\sum_{k=1}^3
\gamma_k(T_k-T_k^\dagger)\right]\lambda\right)^j_b(x)
\right](W)\,
K(W,V)(vF_m^{\mathrm{can}})(V)^{1/2}.
\end{aligned}
\tag{7}
\]

The plus sign on the contact part is the product of the original
`-1/2` in the linked mark with the minus sign in (6). The outgoing
and incoming products have their distinct displayed orders. All
spatial transports in the inserted Wilson stencil use the middle
configuration `W`; they have not been commuted through its
coefficient or through `F_m^can`.

Equation (7) is the **joint density-contact and magnetic part** of
the entire linked mark. The central boundary-row part on the right
of PR 217 [4, (6)--(7)] is also still present in that entire mark.
Nothing in (7) identifies or discards it.

## 4. Exact separated physical Ward replacement

The full original Wilson operator has

\[
D_W(m)=B_m+\frac12\sum_{i=1}^3\gamma_i(T_i-T_i^\dagger)
-\frac12\bigl[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger\bigr].
\tag{8}
\]

Consequently,

\[
\begin{aligned}
\left[B_m-I+\frac12\sum_i\gamma_i(T_i-T_i^\dagger)\right]\lambda
={}&D_W(m)\lambda-\lambda\\
&+\frac12\bigl[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger\bigr]\lambda.
\end{aligned}
\tag{9}
\]

In (8)--(9), `T_0` is the actual covariant temporal shift, including
the antiperiodic sign on a seam crossing. It is not a translation
of the whole marked observable. The spatial configurations in the
linked coefficient of (7) remain fixed at their original three
positions. In the same central frame just specified, away from the
seam its two source values are

\[
\begin{aligned}
(T_0\lambda)(x,t)
&=(\operatorname{Ad}U_0(x,t))\lambda(x,t+1),\\
(T_0^\dagger\lambda)(x,t)
&=(\operatorname{Ad}U_0(x,t-1)^{-1})\lambda(x,t-1).
\end{aligned}
\]

A wrapped source has the original additional minus sign. Thus the
temporal source and each ordered linked coefficient in (10)--(11)
use one common frame; no independently transformed spatial slices
are subtracted.

The original finite Berezin equation [5, (13)] applies to the full
linked coefficient times the complete opposite source `chi(0)^T`.
Differentiate with respect to the original gluino at `(x,t)`.
The linked coefficient is Grassmann-even and depends only on gauge
links, so its fermion derivative is zero. The full opposite current
has its only gluino at time zero. Since `t=N/3>=12`, the derivative
of that source is also zero. Thus, with every original gauge link
still integrated,

\[
\begin{aligned}
&\left\langle
\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)
\Bigr\}\Bigr]
(D_W(m)\lambda)^j_b(x,t)\,\chi(0)^T
\right\rangle=0.
\end{aligned}
\tag{10}
\]

This is a finite Berezin-polynomial identity. It uses no inverse
of `D_W`, no division by a background Pfaffian, and no sign
assumption for the source-bearing functional. In particular it
holds on the full original signed-mass cap, including singular
many-time fermion matrices. Temporal holonomy remains integrated.

Substitute (9) into the entire joint source (7) and use (10).
The exact result, as a complete spinor pairing, is

\[
\begin{aligned}
&\left\langle\left[
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\sum_x\chi_a^B(x,t)
\right.\right.\\
&\quad+\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)
\Bigr\}\Bigr]\\
&\qquad\left.\left.\times
\left(\left[B_m-I+\frac12\sum_{k=1}^3
\gamma_k(T_k-T_k^\dagger)\right]\lambda\right)^j_b(x,t)
\right]\chi(0)^T\right\rangle\\
&=\left\langle\left[
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
\sum_x\chi_a^B(x,t)
\right.\right.\\
&\quad-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\Bigl[T_j\Bigl\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)
\Bigr\}\Bigr]\\
&\qquad\left.\left.\times
\left(\lambda-
\frac12\bigl[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger\bigr]\lambda
\right)^j_b(x,t)
\right]\chi(0)^T\right\rangle .
\end{aligned}
\tag{11}
\]

Both coherent orders have already been assembled in (6), and every
coefficient in (11) has its original order. The covariant temporal
sources at `t-1` and `t+1` lie within the same original three-slice
marked strip. The opposite source strip and the two exterior
thermal arcs are unchanged. No shift has been made in the linked
gauge coefficient, the magnetic source or the opposite full current.
Equation (11) is stated strictly in the complete original Berezin
integral, with the original exterior sewing. Its neighboring
gluinos are inserted at their actual boundary slices with the
displayed temporal transports. They are not reinterpreted as a
new `F_m^can[lambda]` at the middle slice. Translating them back to
a transfer expression would require the source normalization at
each actual boundary and the original coherent ordering from [2].

The same Berezin identity at the other original source placement
has disjoint fermionic support as well. Applying the inherited
reflected spinor readout to both equalities and taking their
original one-half average gives (11) inside the real
Hilbert–Schmidt pairing of the complete current. This does not
add the two conjugate placements without that half factor.

The retained boundary-row part has an equally explicit consequence.
The same complete Gaussian equations give

\[
\begin{pmatrix}
\epsilon(c^\dagger)^T vF_m^{\mathrm{can}}\\
vF_m^{\mathrm{can}}c
\end{pmatrix}_{\!a}
=vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m+\frac12\sum_i
\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)_a
\right].
\tag{11a}
\]

In the same separated pairing, (8) replaces the source in (11a)
by the covariant temporal-neighbor sum
`[(1-gamma_0)T_0+(1+gamma_0)T_0^dagger]lambda/2`.
Its sum with the contact source in (11) is exactly `lambda`, with
the original linked coefficient and its original `-1/2` unchanged.
Thus recombining the two parts returns the original whole linked
mark. The temporal Ward replacement alone gives no cancellation
or estimate of that whole mark. A successful comparison must use
the actual linked coefficient, both source positions and the
magnetic term beyond this exact recombination.

## 5. Gauge covariance, complete source response and the remaining comparison

Each spatial or temporal transport in (6)--(11) returns its gluino
to the marked site before color contraction. The new source
therefore has the same adjoint covariance at that site as the
original one. In a charged transfer resolution the source can
still generate spin three halves from a fundamental intermediate
state. It is retained until the complete physical output selects
the actual returning channel, exactly as proved in PR 217 [6,
(5)--(9a)]. The Berezin step (10) is performed on the complete
original integral and inserts no intermediate physical projection.

The four-gluino force is not deleted by this source-order Ward
identity. If a subsequent Haar derivative is applied to its full
source, the original response formula differentiates both its
Wilson-stencil coefficient and its density. The latter is the
joint source

\[
\begin{aligned}
-vF_m^{\mathrm{can}}\!\left[
\left(\left[B_m-I+\frac12\sum_i
\gamma_i(T_i-T_i^\dagger)\right]\lambda\right)^j_b(x)
\left\{
\beta L_e^k\sum_{p\ \mathrm{spatial}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right\}\right].
\end{aligned}
\tag{12}
\]

The linear source preceding the braces keeps its displayed order;
the source map acts on the entire polynomial. Pairing its cubic
part with the opposite complete current retains four gluinos.
There is also the coefficient derivative of the spatial Wilson
stencil and the derivative of every linked gauge coefficient.
Equation (12) records the already matched response [7]; it is not
a new force matching calculation or a claim that a source-order
commutator itself is a gauge-force insertion.

The full original normalization remains

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{13}
\]

Thus (11) selects a more specific next estimate: the complete
signed covariant temporal source difference with its unchanged
linked curvature coefficient, jointly with the magnetic term and
the retained central boundary-row part, relative to (13). A bound
for a temporal difference of the **complete current** cannot be
substituted without accounting for the change of that curvature
coefficient, the different source positions and every product
contact. The companion calculation investigates that comparison.

No term in (11) has been bounded separately by an unmarked trace.
The scalar subtraction from the earlier packet is not used as a
bound on the whole mark. No coupling average is used: the identity
holds at the prescribed `beta_N=4 log N`. No signed physical
smallness estimate, numerator sign, admissible mass or scored leaf
is claimed here. The full interacting `N=36` integral was not
executed.

## 6. Finite verification scope

`verify_joint_density_contact_ward.py` passed two exact check groups
with Python 3.12.14 and SymPy 1.14.0. Its single generated receipt is
`joint_density_contact_ward_checks.json`.

1. The full Gaussian check uses all six canonical modes and all
   64 occupations, the original `B_m,A_can` forms, three
   noncommuting rational `SU(2)` adjoint links and both mass-cap
   endpoints. It checks 24 Gaussian source rows, 24 nonzero density
   contact rows and four whole-spinor/boundary recombinations.
   Omitting the pairing matrix or reversing the spatial Clifford
   sign fails the exact comparison.
2. The thermal check compares 96 ordered coherent coefficients
   against full 64-occupation Fock sums at periods 36 and 39 and
   both original source placements. It also checks 192 separated
   Ward/actual-neighbor equations, four antiperiodic seams and
   eight coincident contacts. This second audit uses one spatial
   site with flat spatial links and both mass-cap endpoints.
   Reversing the source sign or changing the seam fails.

These finite algebra audits do not execute the original `N^3`
spatial volume or its interacting gauge integral. In particular,
the flat-spatial thermal fixture is not used to establish a
magnetic cancellation. The audits check source signs, full
Gaussian pair terms and temporal placement before the surviving
signed comparison identified after (13).

## Immutable inputs

1. `n1/research/intrinsic_covariance_20261125/local_mass_sources.md`,
   equations (1), (5), (18): complete canonical density and source
   normalization; input blob `e6b20fe67c6b3eb77cd533cd5a42bbae62d88544`.
2. `b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md`,
   equations (8), (11)--(13), (21)--(23): original source map,
   conjugation and full physical sewing; blob
   `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.
3. `b08_complete_current_20261128/anchor/complete_electric_commutator_anchor.md`,
   equations (4)--(7b), especially fixed-frame equation (5a); blob
   `5b013f1017b0f2960e0758a0222da8b881785814`.
4. PR 217 `b08_combined_current_20261129/transfer/combined_source_contacts.md`,
   equations (1), (4)--(9): two ordered contacts and complete linked pairing.
5. `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (2), (13): complete Wilson operator and finite Berezin equation;
   blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
6. PR 217 `b08_combined_current_20261129/physical/complete_physical_charge_blocks.md`,
   equations (4)--(9a): charged intermediate states and final physical return.
7. `b08_native_transport_20261129/physical/native_signed_force_pairing.md`,
   equations (3)--(5): complete joint density force; blob
   `8524ffdc399512f358ec09c21c712990f25b5316`.

Paths beginning with `b08_` are relative to
`n1/research/cliff40_20261126/15` at the immutable PR 217 input.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/joint_density_ward`.
