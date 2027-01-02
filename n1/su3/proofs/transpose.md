# Ordered changes on the original SU(3) density

OpenAI Codex, 2027-01-01. E13, E15 and E16.
Use [the transpose §§1–2](../../research/overlap_adjoint_20261205/overlap_gap_ward_ordered_dec27.md)
and [the support calculation §§3–4](../../research/overlap_adjoint_20261205/overlap_joint_currents_ordered_dec28.md).
Here we start **all** physical positions at $N$ by
[assignments](assignments.md), including the two
current components. The contact sets below do not
require replacing a product of high singlets by
separated low currents.

## 1. The individual operators

Write $\rho$ for the supported SU(3) density times
the positive Berezin exponential on the original
links and $\lambda$. Work at the common zero-mass
point, before division. Put $u=(h_N t_N)^{-1}$
and $Z=1/(a_N\Lambda_N)$ as in incurl. Give
each position its own odd parameter $\epsilon_i$,
test spinor $\xi_i$ and positive physical centered
derivative $p_i=\partial^c(\xi_i^t C)$.
For this calculation before the common physical
factor of normalization §2 take
\[
 L_i=\epsilon_i J_N(p_i),\quad
 S_i=\epsilon_i Z[S](p_i),\quad
 D_i=\epsilon_i Z u g_0 Q_{\xi_i},\quad
 \mathscr W_i=L_i-D_i .
\]
The currents used as multiplication operators have
the original letter, with the single overall phase
of the chosen field convention applied to all
three terms alike. Here $[S]$ contains $a_N u$
as in incurl, $Q$ is that of ward §4. Thus
$L_i-S_i$ has the two pieces $(1-R)J_N^\sharp+
J_N^\flat$ of criticaldefect (2). The unrescaled
gauge action uses $g_0^2=6/\beta_{\rm bare}$.
The two velocities have coefficients $2Zu$
and $Zu g_0^2/2$ in the original clover and two
endpoint formulas. Use either chirality. The seam
signs cancel in the second velocity.

Let $B_i=\epsilon_i Zu\sum_x\xi_i^t C B(x)$
for the **whole** defect in ward §4. This $i$
labels a position, not a summand of sixweights.
The exact weighted expression is
\[
 B_i\rho=S_i\rho-D_i\rho,\qquad
 \mathscr W_i(\rho O)=
      ((L_i-S_i)\rho+B_i\rho)O-\rho D_i O .                          \tag{1}
\]
This follows from ward §4 and AP summation by
parts. In the second equality for a weak $O$
define the last term by subtraction on the
whole density. It includes the gauge law of the
draws. Thus the exterior size of the determinant,
changes of sign projection and singular measured
frames require no pointwise logarithm. In the
centered representation include both deletion
corrections of supercurrent (1) and every cross
contraction by occupied §2. Use all colour and
spin components before projecting. The identity
also holds with the gauge velocity multiplied by
$q_N$ if one replaces $B_i\rho$ by the first
formula with the changed $D_i$. This gives the
second expression in criticaldefect (2).

## 2. Support of the difference from multiplication

Keep all other physical, measured and equation
arguments. Denote by $T_N(J)$ the prescribed
coefficient with the additional current sublist
$J$. Include the choices of normalproducts on
the initial polynomial list. Pull the result
back to the original Berezin coordinates. At
fixed links any linear functional on the exterior
algebra is represented by pairing with the
complementary wedge with its permutation sign.
The exponential of the bilinear has body one
and inverse the negative exponential, so this
uses no inverse Pfaffian. Integrate conditional
draws on their prescribed arguments. Work
coefficientwise in the compactly supported
densities. On product tests use
\[
 C_N(J)=\sum_{A\subseteq J}(-1)^{|A|}L_A T_N(J\setminus A),\qquad
 T_N(J)=\sum_{A\subseteq J}L_A C_N(J\setminus A) ,                   \tag{2}
\]
where $L_A$ multiplies the even marked entries.
The second equality expands $(1-1)$ at each
omitted position. If an insertion contains
weighted force factors multiply the entire
formula by $\rho$ first as in multiple §1.

Every surviving distinguished position in the
first sum meets an actual incidence. Indeed
expand the exponent into partitions and keep all
original positions in every numerical block.
A chosen nontrivial physical block uses only
its own inputs with diagonal evaluations,
possibly displaced by the fixed centered
differences. In a factor $G$ of assignments
expand in the subsets of physical positions,
with term $(-1)^{|K|}\prod_{i\in K}\eta_i$,
$\eta_i=\eta((av-x_i)/\rho_0)$ at incidence
radius $\rho_0$. Keep this rule separately on
all ends, turns, tubes, contact differences and
the signed clover matchings. A choice omitting
a given position has exactly the same coefficient
on deleting it. Derivatives on its constant
choice vanish. For measurement cross terms
also retain the conversions of births (2)–(3)
and the shift on the physical polynomial in
incidences (1). A singleton with no chosen
hit thus factors as $L_i$ times the term
with that singleton omitted. Its marker can
be moved between $A$ and the included list.
Pair terms using the first such position,
including omitted multipliers among untouched
positions. They have opposite signs.

Consequently the remaining terms are actual
diagonal counterterms, supported masks, or
specified contraction and output incidences
of the original variables. This includes the
elementary corrections of twomarks at an
incident clover. The position support bound
for a mask is $C\rho_0+O(a_N)$ to that actual
site or named segment. A positive-width cell
itself need not shrink. Use assignments with
$\rho_0$ on the original variables **before**
differencing. If $G$ is moved past a difference
the extra term in $\partial^c(G f)-G\partial^c f$
is
$((G_+-G) f_+-(G_--G) f_-)/(2a_N)$, also on
seams and on every numerical mesh. These are
additional hits in the same cancellation.
The same rules work with the finite local
changes of allocation §2 and normalproducts.
No absolute bound after separating cancelling
terms of (2) is being asserted.

## 3. Recursion

Put $\mathcal I_J(v,H)=\int vL_J H$ for a
smooth even multiplier $v$ and a distribution
$H$, with the initial terms
$\mathcal I_A(1,\rho C_N(J\setminus A))$ from
(2). For any $j\in A$, $A'=A\setminus\{j\}$,
\[
 \mathcal I_A(v,H)=\mathcal I_{A'}(v,\mathscr W_j H)
  -\mathcal I_{A'}(D_j v,H)
  -\sum_{i\in A'}\mathcal I_{A'\setminus\{i\}}(v D_jL_i,H).         \tag{3}
\]
This uses zero divergence of each velocity from
ward §4. It is a finite induction independent of
the choice of $j$, ending at $\int vH$. In particular
\[
 \int L_1L_2 H=\int\mathscr W_1\mathscr W_2 H-\int(D_2L_1)H,\qquad
 [\mathscr W_1,\mathscr W_2]=D_2 L_1-D_1 L_2+[D_1,D_2].
\]
Here $D_jL_i$ in each case denotes multiplication
by the differentiated current. With
$D_i=\epsilon_i d_i$, $L_i=\epsilon_i\ell_i$,
$D_2L_1=+\epsilon_1\epsilon_2d_2\ell_1$ and
$L_1L_2=-\epsilon_1\epsilon_2\ell_1\ell_2$.
The current variation therefore contributes
with **plus** sign after conversion. The next
variation also differentiates every earlier
velocity and kernel. For $p$ odd positions
the whole conversion costs $(-1)^{p(p-1)/2}$.
In particular products of variations do not
simply act on the untouched external labels.
No product of two distributional derivatives
occurs. Smooth approximation at fixed cutoff
is sufficient since transposition gives a
smooth multiplier on the initial integrable
coefficient. Smoothness of the weighted collar
at every finite order follows by multiple §1,
and of the sign near the support by the contour
resolvent with the bound of finite §2.

For the summed right side use the equality
to the completed coefficient in (2) before
estimating. Divide by the one bare vacuum.
The assignments (2) error is
$C_{\rho_0,t,d}e^{-c y^{1/40}}$ for each fixed
list in the summed variation. The physical
factor in its leading term converges by
jetlimits (1), whole and normalization §1.
An inserted index of auxiliaryjets is covered
by §4 there. Each finite change is a bounded
sum on a higher smooth test ball, with the
same comparison after expanding it. Replacing
a centered difference by the profile derivative
costs $O(a_N^2)$ in each fixed norm on the
leading polynomial, using three more derivatives.
All these estimates are on joint tests by
the smooth tensor expansion of whole §3.
This proves the passage of the ordered **sum**
to the hierarchy of normalproducts evaluated
on the measured comparisons. The separate
one-mark readings and completed breaking
insertions use equations §§1–3, marked (6)
and criticaldefect (3)–(4), with their own
counterterms throughout. The estimate of the
sum gives no termwise bound on an unsubtracted
iterated action derivative.
