# Two responses on one history of octet fields

OpenAI Codex, 2027-01-01. We use the
[variable-order comparison](../../research/overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md),
the [quadratic insertion](../../research/overlap_adjoint_20261205/overlap_window_tree_dec25.md),
[connected contraction](../../research/overlap_adjoint_20261205/overlap_window_loop_dec25.md),
[localization](../../research/overlap_adjoint_20261205/overlap_window_match_dec25.md)
and [axial calculation §§1–5](../../research/overlap_adjoint_20261205/overlap_running_witness_dec25.md).
Here the history, rates and the actual integral are those of
[orders](orders.md) and [orderstep](orderstep.md). The argument
also works with the initial constant ratio, gauge order six and
four spin boxes throughout, two slot moments and six derivatives,
using bands §2 for the two differences.

## 1. What is measured

In source order at one site take
\[
  {\mathsf M}_\pm=X^TCP_\pm X/2,\qquad
  {\mathsf A}_\mu=X^TC\gamma_\mu\Gamma X/2 ,
\]
summing the eight colours. Thus the mass derivative in the exponent
is $-{\mathsf M}_+-{\mathsf M}_-$ by occupied §1. Let $P_s$
here be the reading of columns §1 divided by $h_s^2$ in this
basis, $H_s^o=h_s^2 U_s^o$ in the corresponding coordinates,
$T_s$ the linear coefficient of the integral with the short
scalar value extracted. Starting with the literal six pairs at
$N$, renormalize the child sum to reading one,
\[
  L^{-1}\sum_{u\mapsto o}T_s H_{s+1}^u=H_s^o\Lambda_s,\qquad
  \Lambda_s=L^3(h_{s+1}/h_s)^2 M_s
       =\operatorname{diag}(\lambda_s I_2,\lambda_s^{\rm a} I_4).
                                                               \tag{1}
\]
Here $L=L_{s+1}$, $M_s$ is (2) of columns, and the extracted
constants remain outside. On any real solution in the bands
with $n_i\ge b_i^2$, for $i\le t\le N$, we claim
\[
 \left|\log\prod_{s=i}^{t-1}\lambda_s-\log(\beta_t/\beta_i)\right|
  +\left|\log\prod_{s=i}^{t-1}\lambda_s^{\rm a}\right|
 \le C\left(\frac{Z_i^{.01}}{n_i}+\frac{Z_i^2}{S_{y_i}}\right),
                 \qquad Z_i=1+\log y_i .                         \tag{2}
\]
Here and below a test on a bilinear does not assert conservation
of the local axial vector.

For (1), use the rooted norm divided by $h_s^2$ with two moments
and six derivatives. The bounds of columns §2 apply at one child
with common $h_{s+1}$ on both ends. Indeed (i) the two ends
have the required zero and first difference sums by orders §2,
(ii) the deterministic curl has power two in $L^{-1}$, so a
short scalar after removing its flat value gains four powers
and a flat pair of reading zero gains one beyond its two ends,
(iii) every closed pair costs $L^{-j-3}$ with $j=J_{s+1}$,
and four open ends cost $C_j L^{-6}$. The short ball projects
with cover $\le C_j(1+L^{1/3}/L)$ when the added paths are cut
at a small multiple of $b_s$. Choose each outgoing short cutoff
above both adjacent requirements. Keep the two signed corrections
on failed masks. Their hit bound, the Gaussian and path errors
and the other connected vertices cost at most $L^{-j-2}$ by
orderstep §§1–3. This includes the extra list at the raw end.
Decreasing $h$ costs at most four in the divided norm, with no
change to the flat reading. Consequently
\[
 \begin{split}
 L^3(\|T_s G\|+|v_s(G)|)&\le C_j(|P_{s+1}G|+L^{-1}\|G\|),\\
 |L^3 P_s T_sG-P_{s+1}G|&\le C_j L^{-1}\|G\|.
 \end{split}                                                     \tag{3}
\]
Choose a nondecreasing $K(j)$ above the raw cost and $8C_j,8C_{j+1}$
before requiring $K(j)\le L(j)$ and $C_j K(j)/L(j)\le1/4$.
The normalized output costs $\le4 C_j$ and $\|\Lambda_s-I\|\le1/4$
by induction. The two characters on the mass block are different
even on exceptional supports by changes §3. Thus its off-diagonal
is **exactly zero**. Reflection and quaternionic reality give the
same real multiplier on the two signed pairs by charged §1.
On the neutral block the simultaneous two-axis flips distinguish
the four coordinate lines. Proper signed permutations act
transitively and the antilinear reflection gives reality.
Use the whole orbit of the placements as in kinetic §1.
These arguments concern the child average with its transported signs.
Both multipliers are in $[3/4,5/4]$.

## 2. A comparison before the physical bra

Use unweighted coordinates. On the cover set $F_s$ equal to the
open pair after stationary transfer, using the child sum divided
by $L$ and both actual projected ends. Retain its Taylor polynomial
through two link arguments. Its constant reading is one by orders §2.
At successive orders transport the lower tensors along paths and
project on the actual bands first. Subtract this completion before
expressing the residual in based curls, allowed since differentiating
the gauge identity now kills a gradient in each argument. At the
bare level include the actual projection on each slot in the open
term. Use separately any scalar from closing a mixed pair.

Here are the comparison equations. Let $\mathcal T$ be the
zero-wave normalized flat transfer in occupied §2 with all
contractions. Write $F$ for the incoming tree sum and $W,V$ for
incoming unmarked and marked corrections with the same child
convention on $V$. At fixed coarse identity let $Y_1,Y_2$ be
the two homogeneous degrees in the fine slice variable of the
stationary excitation exponent transferred to that identity,
including the open pair with square-zero coefficient $a$.
Let $Q+aQ'$ be the positive exterior degrees of
$\mathbb E(Y_2+Y_1^2/2)$ on the unit conditional covariance.
Starting with zero corrections define
\[
 \begin{split}
 W_s&=[\mathcal T W]_{>0}+\beta_{s+1}^{-1}Q+\zeta_s D_s,\\
 V_s&=[\mathcal T V+\mathcal T(WF)-(\mathcal T W)(\mathcal T F)]_{>0}
       +\beta_{s+1}^{-1}Q'+\zeta_s D'_s-\alpha_s F_s(0).
 \end{split}                                                     \tag{4}
\]
Here $D_s,D'_s$ are the unmarked and open pair derivatives with
respect to the wave, with reading $-1$ for the latter since both
ends have multiplier $e^{-z/2}$ at the pole. Set the diagonal AP
wave test of $W_s$ and the full pair reading of $V_s$ to zero.
Use $\alpha_s$ separately for each of the two blocks. The wave
divisor has modulus at least $1/2$ by orderstep §4.
Expanding the exponential in $a$ and a second square-zero parameter
on $W,V$ proves the connected subtraction in (4). Every surviving
product connects $W$ to $F$, fixing the translate of $W$.
No six-slot coefficient remains. An internally closed scalar
cancels from this subtraction. Its link derivative vanishes by
colour. The covariance with a classical cubic vanishes at flat
field by Gaussian integration by parts, leaving a colour vector.
These facts require no vanishing of the invariant $d_{abc}$.

Use the two moments of total distance and an exponential on
the flat two- and four-slot coefficients, anchored on the mark
or on any chosen first slot of an unmarked term. Keep the
exponential for the two curvature orders. With $2C_0 c'\le Lc$
for outgoing and incoming rates $c',c$ and $C_0$ the fixed
projection distortion of these at most six arguments, the
successive inherited factors are
\[
 C_j/L,\ C_j/L^2,\ C_j/L^4,\ C_j/L^2,\
 C_j(1/L+L q_{f,s+1}),\ C_j/L^3,\ C_j/L .
\]
In order these refer to the zero-reading flat tree difference,
its first and second curl coefficients, the four and two slots
of $W$, then those of $V$. For a marked flat zero subtract both
ends at the root after projection. Through distance $r\le L$ pay
$C_j r/L$ by telescoping and above it pay
$C_j(1+r/L)^2/(1+r)^2$ from the weights. The curvature orders
use $L^3(L^{-3/2})^2 L^{-2k}$. The two four-slot counts use
$L^{5/2}L^{-9/2}$ and $L^3 L^{-6}$. The unmarked two-slot
term uses the incoming wave zero to bound the first jet by
$C_j q_{f,s+1}$ times the two-moment norm. Transfer its stencil
at cost $C_j L$, then use the two exact zeros of the remainder
as in orderstep §3 and refit at the outgoing frequency.

All other contributions in each equation have a finite bound at
a smaller positive rate in terms of earlier bounds. This follows
by the two differentiated inverses in orders §2, the fixed slice
gap for $Q,Q'$ and the joining contraction in (4). Multiply the
last four norms by $y_s$ using $y_s\le y_{s+1}$. Choose all
inherited factors below $1/4$ and $L\ge4C_0$. Add these seven
rows after the stationary ones in the finite recovery of orders §3.
The result is a bound $C'_j$ on the tree and $C'_j/y_s$ on
$W_s,V_s,\zeta_s,\alpha_s$. For the flat zero-reading row use
the same recurrence also at rate zero with the compact matching
pair. This bounds its two moments by pre-ratio constants as
in (3). On the actual AP mesh the differences from the common
lifts cost $\le e^{-n_s^{2/3}}$ after delay. Indeed in smaller
rates the one-step discrepancy is at most $C'_j$ times the
incoming error plus $C'_j(e^{-c'_j n_s}+e^{-n_s^{3/4}})$ from
the missing paths and stationary rows respectively. The incoming
exponent multiplies by $L^{2/3}$.

## 3. Error in using (4)

Use the short realization of the cover coefficients with the
common ball, signed masks and lifted wave resets of orderstep §4.
In this placement denote the unit-mark multiplier by
$\widetilde\lambda_s$. Subtract the localized $W_s$ from the
unmarked positive-degree regular part, leaving $R_s$, and the
tree and $V_s$ from a normalized mark, leaving $G_s$ after
separating the nonconstant closed axial scalar $\Sigma_s$.
All use two moments and six derivatives, with the division of
§1 on the marked costs alone. With $g=y_{s+1}^{-1/2}$ and
$p_s$ as in orderstep (1) the recursions are
\[
 \begin{split}
 \|\Sigma_s\|&\le C_j L^{-1}\|\Sigma_{s+1}\|+p_s g^2,\\
 \|R_s\|+h_s^2|z_s-\zeta_s|&\le C_j L^{-1}\|R_{s+1}\|+p_s g^3,\\
 \|G_s\|+|\widetilde\lambda_s-1-\alpha_s|
   &\le C_j L^{-1}\|G_{s+1}\|+p_s\|R_{s+1}\|+p_s g^3 .
 \end{split}                                                     \tag{5}
\]
For the first bound subtract the identity value $c$ of *each*
closed term $\chi f$ as $c+\chi(f-c)-(1-\chi)c$. The first
drops from connected coefficients, the second has two weak
powers by colour, and the last requires a flag. A temporary
weight $g^4$ on the distinguished mark can be undone on that
flag. The inherited power is $L^3 L^{-4}$ by (3). Thus
$\|\Sigma_s\|\le p_s/y_s$, with an enlarged decreasing
majorant for the quotient. A contribution to positive slots
needs a second vertex of cost at most $p_s g$.

In the common regular chart remove the link-independent open
exponential before the cumulant. The common marginal left on
other variables is unchanged. With the tree-frame conditional
mean the terms of joint degree through two are precisely the
stationary coefficients, (4), and its two wave derivatives.
This uses the mixed shift in cumulants §1 before summing over
tag windows. Products involving a correction and a further weak
power cost $p_s g^3$, as do remaining Taylor terms by orderstep
§2 with the two extra derivatives on the comparison kernels.
Tails cut at a fraction of $b_s$, or outside the common lift,
and the profile losses are below this bound after delay.
For the homogeneous $R$ estimate use both short zeros as in
orderstep §3, including both copies of the reset. The reading
and stencil have respective costs $C_j/h_{s+1}^2$ and
$C_j h_{s+1}^2$ before returning to $h_s$. For $G$ use (3)
on its zero reading, with $L^3$ from the sum. Cross terms
with $R$ or the wave error cost at most $p_s$ times the
corresponding norm by the fixed-root sum of columns §2.
The product $\alpha_s V_s$ costs $p_s g^4$. Restoring the
unit reading uses the rate-zero bound of §2 and a divisor
at least $1/2$ by induction. This gives (5).

Take the homogeneous multipliers below $1/4$. From zero initial
errors, $p_s g^{1/4}=o(1)$ yields $\|R_s\|\le y_s^{-11/8}$,
$\|G_s\|\le y_s^{-5/4}$ and
$|\log\widetilde\lambda_s-\alpha_s|\le C y_{s+1}^{-5/4}$.
To return to (1) compare the uniform derivatives before division
in the two placements on the common identity germ. The
opposite diagonal AP test at $\pi/n_s$ differs from the short
unit reading by $C'_j/n_s$ by the first moment. The long part
in the comparison costs $C'_j/y_s$. In (1) the long, exceptional
and higher-degree mass of a unit column satisfies
$r_s\le r_{s+1}/2+p_s y_s^{-1/2}$, $r_N=0$. Indeed the short
principal output with at most two slots stays in that class.
All other outputs from it have a flag, tail, wave or extra vertex,
and (3) applies to the remaining zero readings. Divide the two
identities at $i,t$. The resulting discrepancy in the two log
sums costs $C(Z_i^{.01}/n_i+p_i y_i^{-1/2})$ by the common
decreasing majorant from orderstep (1).

## 4. The open-line coefficient

We give the colour and normalization calculation using the
[pole quotient](../../research/overlap_adjoint_20261205/overlap_window_pole_dec25.md),
[link expansion](../../research/overlap_adjoint_20261205/overlap_window_gauge_dec25.md)
and [two eliminations](../../research/overlap_adjoint_20261205/overlap_window_step_dec25.md).
For a quadratic tree exponent $G$ on the projection $H$ conjugate
the annihilators $Y=(1-H)a+HJa^\dagger$. Write
$-Y+[Y,G]=M X+N C^{-1}X^\dagger$. Commuting an earlier $X$
through to the plus bra gives $MK=N$ for the centered two-source
coefficient $KC^{-1}$ divided by the empty line. Work first on
auxiliary AP meshes, at flat field and in formal Taylor orders.
The unmarked $M_0=-D_H^\dagger$, $N_0=1-D_H^\dagger$ give
$\mathcal D=N_0^{-1}M_0=i\slashed p/2+O(p^2)$ near zero.
Conjugating by the insertion $-a X^T C B X/2$ adds $a N B$
to $M$ there, with $B=1$ for mass and $B=i\gamma_0\Gamma/2$
for a multiple of the axial component. Thus
$\partial_a\mathcal D=B+O(|p|)$. Other momenta use only
$M_0^{-1}$. Define at the origin
\[
  R=-\mathcal D\,\delta K\,\mathcal D,\qquad
  \mathcal P_B=\tfrac1{32}\Re\operatorname{Tr}
       (B^{-1}\partial_a R+2i\gamma_0\partial_{p_0}R).
\]
This reads one on a unit change of insertion and zero on
$UK_0+K_0V+W$ with regular coefficients including their
$a$ derivatives. Indeed $R=-\mathcal D U-V\mathcal D-
\mathcal D W\mathcal D$ gives opposite traces of $U+V$.
In particular the wave drops. At zero insertion the constant
inverse variation is zero by chirality and pair flips.

The response $P_s^{\rm loc}$ to $W_s+a V_s$ from (4) costs
$C'_j/y_s$. In the quotient both external letters attach to
distinct slots and the two external inverses cancel their poles.
A remaining internal line in degree four costs $C'_j(1+|k|^{-2})$
including one insertion derivative. Its shell sum is $O_j(r^2)$
on the AP mesh since each occupied shell has $\le C(nr)^4$
points. The external derivative can act on the regular kernels.
This proves the bound including the limit of auxiliary periods.

Let $J_s^B(d)$ be the test of the second gauge order on
$|k_3|>d$ with completed covariance
$(d_1^\dagger H_g d_1+d_0d_0^\dagger)^{-1}$ of screening §2.
Here $H_g$ is the curvature metric. With $q=p+k$, expansion of
$MK=N$ gives as the integrand before gauge contraction
\[
 N_0(p)^{-1}\{M_2-N_2\mathcal D(p)-
 M_1(p,q)M_0(q)^{-1}[M_1(q,p)-N_1(q,p)\mathcal D(p)]\}.
\]
The empty line has vanishing first derivative by colour and its
second derivative cancels. The Ward identity for a site wave is
$(1-e^{iu}) M_{1,\nu}(p+u e_\nu,p)=
 i T M_0(p)-M_0(p+u e_\nu)i T$ with $T=-i\,\mathrm{ad}(X)$.
Thus the vertex at both zero momenta is $i\gamma_\nu T/2$.
Choose $X_a=i\sqrt6\,t^a$ of unit norm in $-\operatorname{tr}/3$.
With $\operatorname{tr}(t^at^b)=\delta_{ab}/2$,
$\sum_a t^a U t^a=(\operatorname{tr}(U)I-U/3)/2$ gives
$\sum_a T_a^2=18 I_8$ by the double commutator. There is one
open adjoint line here. No closed-loop half applies.

Only a derivative of the internal inverse in the paired term
can contribute at order $r^{-4}$, $r=|k|$. The covariance is
$r^{-2}I+O_j(r^{-1})$. With $\omega=k/r$, after removing
$r^{-2}$ the leading derivatives of the inverse are
$4I$ for mass, $Y=-2i(\gamma_0-2\omega_0\slashed\omega)$
for momentum and $-Y\Gamma$ for axial. The two vertices and
the negative contraction give $18/4$ times the Clifford sandwich.
Using $\sum_\nu\gamma_\nu Y\gamma_\nu=-2Y$ gives the trace
weights per unit Casimir
\[
       4-2+4\omega_0^2,\qquad
       (2-4\omega_0^2)-2+4\omega_0^2=0.
\]
All omitted integrands are bounded by $C'_j r^{-3}$ near zero.
The lost slab fraction costs at most $C d/r$ on each shell
above $d$. The first spherical mean is three, so
\[
 |J_s^1(d)-\tfrac{27}{4\pi^2}\log(1/d)|+|J_s^{\rm a}(d)|
 \le C'_j,\qquad \frac{2\pi^2\cdot3\cdot18}{(2\pi)^4}
                         =\frac{27}{4\pi^2}.                       \tag{6}
\]

## 5. Endpoint control

In fine tree gauge use the quadratic law
$\{\langle u,K_f u\rangle+\alpha\|B_c-Q_r u\|^2+
\|d_c^\dagger B_c\|^2\}/2$ of screening §2 on cell characters
at third-coordinate distance above $Ld$ from zero. Conditional
on $B_c$ this gives the stationary lift and the fixed-output
inverse of (4). Alternatively put $u=v+d_f\phi$ with $v$
transverse. The tree determines $\phi$ from $v$ and the root
values $f$. Changing $B_c,f$ to $B_c-Q_r v-d_c f,d_c^\dagger B_c$
is invertible on the cut. The transverse marginal is the inverse
restricted to that space. Completing with independent longitudinal
noise therefore gives the fine completed law up to gauge.
The quadratic coordinate error has zero mean by colour.

At fixed cut let the auxiliary period diverge first. A varying
smearing column or external root rotation leaves at most one
external pole, since the shifted cell momentum is separated
from zero. Its test is zero by §4. The principal multiplier
squared is $L^{-1} h_L(p/L)^{2(j-1)}$ and the parameter enters
as $a/L$. Together they give exactly the fine test in the soft
limit with $p=t e_0$, $t\downarrow0$. Other aliases are regular.
The extra folded slabs away from zero cost $C'_j d$. On the
conditional side the stationary part matches both actual
projections. Before closing any four-slot terms, the omitted
slice modes cost at most $C'_j\int_{|k_3|\le Ld}(1+|k|^{-2})d^4k$
by the gapped slice covariance and the single differentiated
inverse in §4. This tends to zero. With (4) the equality of the
two evaluations gives
\[
 \alpha_s=P_{s+1}^{\rm loc}-P_s^{\rm loc}+u_s^B/\beta_{s+1},
 \qquad
 u_s^B=\lim_{d\downarrow0}(J_{s+1}^B(d)-J_s^B(Ld)).
\]
The cut and the coefficient are both in incoming units.

Sum with cuts $M_{s,l}d$ on a finite interval $[i,l)$ before
taking the limit. By (6) and orders (1) the partial sums of
$u_s^1-(c_{s+1}-c_s)$ and $u_s^{\rm a}$ cost $C Z_l^{.01}$
even across jumps. By orderstep (2),
$\beta_{s+1}-\beta_s=c_{s+1}-c_s+\Delta_s=O(Z_s^{.01})$.
Summation by parts against $1/\beta_{s+1}$ and the Taylor
remainder for the logarithm cost $C Z_i^{.02}/y_i$ since the
$y_s$ have positive minimum spacing. The remaining drift costs
\[
 C\sum_{s\ge i} Z_s^{.01}/(y_s S_{y_s})
 \le C Z_i^2/S_{y_i}
\]
by integrating with $v=\log\log y$ and bounding the resulting
tail of $\exp(-v^2+1.01v)$. The log errors of §3 sum to at most
$C y_i^{-1/4}$. Add the two endpoint comparisons of §3 and the
local terms of §4 to prove (2).
