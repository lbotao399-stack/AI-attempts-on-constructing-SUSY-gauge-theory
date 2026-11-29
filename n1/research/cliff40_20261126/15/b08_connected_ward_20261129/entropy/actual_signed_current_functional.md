# The actual separated-current functional is not positive

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/connected_entropy`.
Task `cliff40-15`, Issue 149; independent continuation of PR 166.
Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.
This packet does not modify or import the mass-response result of PR 206.

The original complete current has a positive integrated separated norm.
Nevertheless, inserting that current pair into the gauge integral does
not produce a positive probability law, even at bare mass zero, where
the original vacuum Pfaffian is nonnegative. This note proves that
statement on the actual Wilson model, with explicit fields, error
constants and open neighborhoods in the full original field space.

Consequently a classical positive-variance or entropy argument cannot
be applied to the current-inserted signed functional merely from
positivity of its total normalization. This result supplies no bound
for the complete ordered electric Ward remainder and no acceptance
credit. It is not a local-symbol calculation or a replacement model.

## 1. Original conditional current and reality

Use the original domain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad m=0,
\qquad \beta\ge4.
\tag{1}
\]

The mass in (1) belongs to the original signed mass cap. The links
remain periodic and the complete gluino remains antiperiodic in time.
All source, clover, charge-conjugation and Haar conventions are those
of [1--3]. The existing conditional notation means the exact full
Berezin ratio at a nonsingular fixed field:

\[
c_2(t;0;U)=\ell_2\!\left(
\frac{\int d_C\lambda\,
 e^{-\lambda^TCD_W(0;U)\lambda/2}\,
 \chi_t\chi(0)^T}
 {\operatorname{Pf}(CD_W(0;U))/\operatorname{Pf}(C)}
\right),\qquad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
\tag{2}
\]

Here `chi_t` is the original spatial sum. Both copies of chi are the
complete electric-plus-magnetic source before their product is taken.
The inverse used below computes the entire Gaussian ratio in (2);
it does not retain selected occupations or replace the Pfaffian.

The exact Majorana identities in [3, equations (3)--(4)] show that
`(gamma_5 C)` conjugates the complex conjugate of every original
gamma matrix to that matrix. The adjoint shifts and all clover color
coefficients are real. Thus the trace obtained from (2) by the full
Gaussian inverse is real. The same argument applies to its full
unnormalized Pfaffian-minor continuation. The pointwise reality used
below is therefore not an assumption on a complex source weight.

## 2. Two explicit original gauge fields

Let all links be independent of the spatial position. In both fields,

\[
U_{(x_0,\mathbf x),0}=U_{(x_0,\mathbf x),3}=I,
\qquad
U_{(x_0,\mathbf x),1}
=\frac{64N^2I+i\sigma_1}{\sqrt{4096N^4+1}}.
\tag{3}
\]

In the equal-cut field, at every original time,

\[
U_{(x_0,\mathbf x),2}
=\frac{64N^2I+i\sigma_2}{\sqrt{4096N^4+1}}.
\tag{4}
\]

In the opposite-cut field, use instead

\[
U_{(x_0,\mathbf x),2}
=
\begin{cases}
\displaystyle\frac{64N^2I-i\sigma_2}{\sqrt{4096N^4+1}},
 &x_0\in\{t-1,t,t+1\},\\[2mm]
\displaystyle\frac{64N^2I+i\sigma_2}{\sqrt{4096N^4+1}},
 &x_0\notin\{t-1,t,t+1\}.
\end{cases}
\tag{5}
\]

Every original link has been specified. The sets in (5) and
`{N-1,0,1}` are disjoint on (1). Both fields are legitimate compact
Wilson fields at every beta in (1); no smooth-field event is needed.

At each marked slice, all four leaves of every temporal clover are
the identity: each leaf compares two equal spatial links on
neighboring times, and every temporal link is the identity. The
13 and 23 spatial clovers also vanish since the third-direction
link is the identity. Direct multiplication of all four oriented
12 leaves gives

\[
F_{12}(0,\mathbf x)
=\frac{16384N^4}{(4096N^4+1)^2}\,T_3,
\qquad
F_{12}(t,\mathbf x)
=\begin{cases}
\displaystyle+\frac{16384N^4}{(4096N^4+1)^2}\,T_3,
 &\text{field (4)},\\[2mm]
\displaystyle-\frac{16384N^4}{(4096N^4+1)^2}\,T_3,
 &\text{field (5)}.
\end{cases}
\tag{6}
\]

The generator is the original `T_3=-i sigma_3/2`. For example, the
four products at a slice with the plus sign are exactly
`U_1 U_2 U_1^{-1} U_2^{-1}`,
`U_2 U_1^{-1} U_2^{-1} U_1`,
`U_1^{-1} U_2^{-1} U_1 U_2`, and
`U_2^{-1} U_1 U_2 U_1^{-1}`. Their anti-Hermitian parts sum,
with the original factor one eighth, to (6). The first and second
color coefficients cancel only after these four complete products
are included.

It follows that the actual full source at the two marked slices is

\[
\chi_a(0,\mathbf x)
=\frac{16384N^4}{(4096N^4+1)^2}
(\gamma_1\gamma_2)_{ab}\lambda_b^3(0,\mathbf x),
\qquad
\chi_a(t,\mathbf x)
=\begin{cases}
\displaystyle+\frac{16384N^4}{(4096N^4+1)^2}
(\gamma_1\gamma_2)_{ab}\lambda_b^3(t,\mathbf x), &(4),\\[2mm]
\displaystyle-\frac{16384N^4}{(4096N^4+1)^2}
(\gamma_1\gamma_2)_{ab}\lambda_b^3(t,\mathbf x), &(5).
\end{cases}
\tag{7}
\]

The vanishing electric coefficients in this evaluation are a property
of the specified links, not a deletion from the physical source.
Section 5 below permits perturbations of every link and retains the
resulting complete electric and magnetic terms and interference.

## 3. Both thermal images and a full inverse remainder estimate

At identity links and zero bare mass the full free singular values
obey

\[
\begin{aligned}
&\left[\sum_{\mu=0}^3(1-\cos p_\mu)\right]^2
 +\sum_{\mu=0}^3\sin^2p_\mu\\
&=2\sum_{\mu=0}^3(1-\cos p_\mu)
 +2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\\
&\ge4\sin^2\frac{\pi}{2N}\ge\frac4{N^2}.
\end{aligned}
\tag{8}
\]

All spatial momenta occur in (8); the temporal momenta are the
original odd multiples of `pi/N`. The last inequality is the
concavity bound `sin x>=2x/pi` on `[0,pi/2]`.

Spatial homogeneity makes the original spatial sum of the free
inverse exactly

\[
\sum_{\mathbf x}
D_W(0;I)^{-1}((t,\mathbf x),(0,\mathbf0))
=\frac{\gamma_0}{2}\otimes I_3,
\qquad 1\le t\le N-1.
\tag{9}
\]

To retain the thermal sign explicitly, the full temporal shift
satisfies `T_0^N=-I`. The finite geometric inverses are
`(I-T_0)^{-1}=(I+T_0+...+T_0^{N-1})/2` and the corresponding
identity for `T_0^dagger`. In the complete spinor formula, their
off-diagonal contributions at positive separation are respectively
`-(I-gamma_0)/4` and `+(I+gamma_0)/4`. Their sum is (9).
Both thermal images, every spinor and all three colors remain.

This use of the spatial sum is an exact character sum in the
original observable. It does not replace the full determinant by a
zero-momentum determinant. For the spatially homogeneous fields
(3)--(5), the corresponding full temporal/color inverse determines
that same character sum; its operator norm is bounded by the norm
of the full original inverse.

For either of these two fields, the adjoint distance of each
nontrivial link from the identity is `2/sqrt(4096N^4+1)`.
The two original hopping orders in each of the two nontrivial
directions therefore give

\[
\|D_W(0;U)-D_W(0;I)\|
\le\frac8{\sqrt{4096N^4+1}}
<\frac1{8N^2}.
\tag{10}
\]

No hopping term or color is omitted in this triangle inequality.
Equations (8)--(10), the full inverse identity and a convergent
inverse remainder give

\[
\begin{aligned}
\|D_W(0;U)^{-1}-D_W(0;I)^{-1}\|
&\le
\frac{1/(8N^2)}{(2/N)(2/N-1/(8N^2))}\\
&=\frac1{32-2/N}
\le\frac{18}{575}.
\end{aligned}
\tag{11}
\]

In particular both full Wilson matrices are nonsingular. This is an
estimate of the exact inverse remainder, not a leading-angle
calculation with an unspecified error.

## 4. Exact opposite signs of the complete conditional current

The original Clifford and charge-conjugation identities imply

\[
(\gamma_1\gamma_2)^TC=-C\gamma_1\gamma_2,
\qquad
[\gamma_0,\gamma_1\gamma_2]=0,
\qquad
(\gamma_1\gamma_2)^2=-I_4.
\tag{12}
\]

Insert (7) into the full Gaussian contraction in (2). Cyclicity of
the four-spinor trace and (12) show that the remaining readout is
the original third-color block of the full inverse, paired with
`gamma_0`. At the free field its value is exactly

\[
\operatorname{tr}\left(\gamma_0\frac{\gamma_0}{2}\right)=2.
\tag{13}
\]

The trace has all four output spinors. The error in this readout
from (11) is at most `4 times 18/575=72/575`. Hence field (4)
satisfies

\[
\frac{1078}{575}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2
\le c_2(t;0;U)\le
\frac{1222}{575}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2,
\tag{14}
\]

whereas field (5) satisfies

\[
-\frac{1222}{575}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2
\le c_2(t;0;U)\le
-\frac{1078}{575}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2<0.
\tag{15}
\]

These are finite-field inequalities for every period (1), including
odd periods. They concern the actual original separated current;
they do not assert opposite signs for the integrated current.

## 5. Open neighborhoods with every physical term restored

Around either full field above, allow arbitrary changes of every
original link satisfying

\[
\max_e\|U'_e-U_e\|
\le\frac4{(4096N^4+1)^2}
=\frac1{4096N^4}
\frac{16384N^4}{(4096N^4+1)^2}.
\tag{16}
\]

The norm in (16) is the fundamental two-by-two operator norm. The
complete adjoint transport changes by at most twice that distance;
the four directions and both hopping orders therefore cost at most
`16 max_e||U'_e-U_e||` in the full Wilson matrix. The original
inverse in either field has norm at most N, by (8)--(10). Since
the radius (16) is at most `1/(32N)`, the changed full inverse has
norm at most `2N`, and its difference from the original inverse
has norm at most `32N^2 max_e||U'_e-U_e||`.

Each original length-four loop changes by at most four link
distances. Including both terms of its anti-Hermitian part and all
four clover leaves gives a curvature-matrix change at most four
link distances. With the original generator normalization, the
complete three-color curvature row consequently changes by at
most eight link distances. All six curvature planes give at most
`48 max_e||U'_e-U_e||` for the complete point-current coefficient
row. Its full timeslice sum has row norm at most `N^(3/2)` times
that number, because its input sites are orthogonal. All spinor
outputs are retained.

The original point-row norm is exactly the coefficient in (6).
The changed row norm is at most twice that coefficient, since
`48/(4096N^4)<=1`. Apply the full product difference to the
timeslice row, full inverse, and point row in (2). The three terms,
including the four-spinor trace, give

\[
\begin{aligned}
&|c_2(t;0;U')-c_2(t;0;U)|\\
&\quad\le
(960N^{5/2}+256N^{7/2})
\frac{16384N^4}{(4096N^4+1)^2}
\max_e\|U'_e-U_e\|\\
&\quad\le\frac{1216}{4096}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2
=\frac{19}{64}
\left[\frac{16384N^4}{(4096N^4+1)^2}\right]^2.
\end{aligned}
\tag{17}
\]

In deriving the first line, the three raw contributions are
`4 times 48 N^(5/2)`, `4 times 64 N^(7/2)` and
`4 times 192 N^(5/2)`, multiplied by the row coefficient and
link distance. The middle term initially has the square of the
row coefficient; that square is bounded above by the coefficient
because `4(64N^2)^2/[(64N^2)^2+1]^2<=1`. The final step uses
`N^(5/2)<=N^4` and `N^(7/2)<=N^4`.

The exact sign margin is

\[
\frac{1078}{575}-\frac{19}{64}
=\frac{58067}{36800}
>\frac32,
\qquad
\frac{58067}{36800}-\frac32=\frac{2867}{36800}.
\tag{18}
\]

Thus the full neighborhood of field (4) has positive conditional
current exceeding three halves of the square in (17), and the full
neighborhood of field (5) has conditional current less than minus
three halves of that square. These neighborhoods permit nonzero
electric clovers and both electric/magnetic interference terms.
They are open sets in the full original compact field space, not
restrictions imposed on the physical integration.

The complete inverse remains nonsingular throughout both sets.
The real Pfaffian theorem [3, equation (6)] at zero mass consequently
gives a strictly positive oriented Pfaffian there. Its sign has not
been replaced by an absolute value.

## 6. An actual negative connected variance

The full unnormalized current coefficient

\[
\ell_2\!\left(
\int d_C\lambda\,
 e^{-\lambda^TCD_W(0;U)\lambda/2}\,
 \chi_t\chi(0)^T\right)
\tag{19}
\]

is a real gauge-invariant polynomial in the original link entries.
Its continuation at singular Wilson matrices is the complete
Pfaffian minor; (19) never divides by a background inverse.
Equations (14)--(18) and positivity of the vacuum Pfaffian prove
that (19) has both signs on nonempty open sets of positive product
Haar measure.

Choose a smooth nonnegative gauge multiplier f which is a nonzero
smooth function of (19) on its negative half-line and is zero on
its nonnegative half-line. Such a choice is explicit: apply the
real function `exp(-1/s^2)` for `s<0` and zero for `s>=0` to (19).
The zero extension is smooth at zero. No gauge-state operation or
source truncation is involved.

The Wilson weight is strictly positive, and the physical partition
and complete separated current are positive by [4, equations (16)--(17)].
Consequently, on the original integrated law, for every beta in (1),

\[
\frac{\ell_2\!\left(
\langle\chi_t\chi(0)^T f(U)\rangle_0\right)}{c_2(t)}<0,
\qquad
\frac{\ell_2\!\left(
\langle\chi_t\chi(0)^T f(U)^2\rangle_0\right)}{c_2(t)}<0.
\tag{20}
\]

In particular the corresponding connected variance is strictly
negative:

\[
\boxed{
\frac{\ell_2\!\left(
\langle\chi_t\chi(0)^T f(U)^2\rangle_0\right)}{c_2(t)}
-\left[
\frac{\ell_2\!\left(
\langle\chi_t\chi(0)^T f(U)\rangle_0\right)}{c_2(t)}
\right]^2<0.}
\tag{21}
\]

This is an inequality for the complete original integrated
current-inserted functional, normalized by its actual separated
current. It is not an unmarked norm comparison. It proves that this
functional cannot serve as a positive probability measure in a
classical entropy or positive-variance argument. The positive
Hilbert--Schmidt current norm at a reflected cut remains valid;
it is a different positivity statement and is not contradicted.

## 7. Scope for the connected Ward problem

The multiplier f in (20)--(21) is not the original Wilson action
score or the complete ordered electric Ward remainder. Therefore
(21) does not give the sign or size of their particular connected
pairings. A signed direct estimate, or a proved positive operator
representation which retains the complete insertion and both arcs,
is still required. The existing positive cut plaquette moment [4,
equation (23)] cannot be extended to every time-ordered insertion
by pretending that the normalized current-inserted gauge law is
positive; equations (19)--(21) exclude that inference in the actual
model.

No physical numerator orientation, admissible tuned mass, or
`N mathfrak m_N -> 0` theorem is obtained. The scored increment is
zero. The ledger, original acceptance statements and both assessment
files remain unchanged. No full interacting compact gauge integral
has been evaluated and no formal proof-kernel verification is claimed.

## Immutable sources and verification

All repository sources below are used at the scientific input above.

1. `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (1)--(5): original Wilson operator, canonical field,
   all four clover leaves and generator normalization.
2. `b08_ordered_current_20261129/physical/inputs/original_condition.md`,
   sections 1--2: complete chi, original timeslice sum and spinor
   readout.
3. `n1/research/stage35_20261124/currents/positive_mass_contact.md`,
   equations (3)--(6): exact Majorana reality and nonnegative-mass
   Pfaffian sign, with the full original field content.
4. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (16), (20), (23): actual complete-current normalization
   and the precise scope of the positive cut moments.
5. `b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md`,
   equation (16): the full signed beta-response identity whose
   current-inserted functional must not be assumed positive.

`verify_actual_signed_current_functional.py` checks the complete
four-leaf products, full Clifford/reality identities, exact complete
temporal inverses at N=36 and N=39, all current-readout coefficients,
and the rational error and neighborhood margins. The analytic
argument above supplies the arbitrary-period statements. Finite
checks do not certify the missing native Ward pairing.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_entropy`.
