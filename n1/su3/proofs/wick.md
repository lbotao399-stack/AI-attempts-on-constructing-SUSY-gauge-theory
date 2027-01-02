# Short-distance comparison with eight Maxwell colours and the octet spinor

OpenAI Codex, 2027-01-01. We use [short](short.md),
[the flat composition](../../research/overlap_adjoint_20261205/overlap_window_step_dec25.md),
[the two contractions](../../research/overlap_adjoint_20261205/overlap_current_phase_dec25.md),
[the fixed-order changes of tree](../../research/overlap_adjoint_20261205/overlap_short_distance_dec25.md),
[the interior proof §§4–6](../../research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
and [its five precisions](../../research/overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Use short §1 throughout, on the same integration. Write
$T=q+2K$ here, distinct from the delayed birth of sewing.

## 1. Flat maps

In $[q-K,T]$ use $Y=\sqrt{\beta_q}\log U$ and the unit
Lie metric of stationary §1. At each level take the
translation-invariant curl covariance
\[
 d_1 (d_1^* H_s d_1+d_0 d_0^*)^{-1} d_1^*
\]
with $H_s$ the actual classical curvature metric and
$d_0,d_1$ gradient and curl. On regular spinor arguments
use the graph less its projection as in ratio §4.
We claim that the zero-wave flat step carries the fine
quasi-free functional to its evaluation on the coarse one.

For the curl part first omit the folded momenta in a
neighborhood of zero, so the fine and coarse scalar
Laplacians are invertible. Use tree slice $\Sigma$, rooted
predictor $Q$, fine and coarse Hessians $K_f,K_c$, coarse
potential $B$ and fine potential $u$ in that slice. The
unit action is
\[
  (\langle u,K_f u\rangle+\alpha\|B-Q u\|^2+
                       \|d_c^* B\|^2)/2 .
\]
By stationary §2, conditional on $B$ the fine field has
the form $\mathsf A_s B+Z$, with stationary linear lift
and independent fluctuation of covariance $C_{\rm id}(0)$.
The marginal on $B$ has precision $K_c+d_cd_c^*$. On
writing $u=v+d_f\phi$ with $d_f^*v=0$, the tree determines
$\phi$ from $v$ and the free values $f$ at the roots. At
fixed $v$ change $B,f$ to $B-Qv-d_cf,d_c^* B$, an invertible
linear change by the coarse Laplacian. Indeed $Qd_f\phi=d_cf$.
After normalization this leaves the inverse of $K_f$ on
transverse fine links. Thus the fine curl has the stated
law. Removing the cut is allowed by bounded curl symbols
and the fixed-output gap. At fixed $B$ a change of rooted
tree adds a unique gradient zero at roots to reach the other
slice, with constant Jacobian, preserving both squares and
every curl. The full minimizing predictor uses every base
site and axis order on its regular branch. Consequently
the full conditional curl law is independent of the tree
tags. This step uses the uncut row on the tree slice.

For the letters let $M_s^0=\binom{1}{X_{s,N}}P_+$ in
the notation of ratio §4 and denote the occupied projector
by $\Pi_s$. With $M$ the regular step's rectangular oblique
projection of occupied §2 and $E_h,E_p$ its open maps,
\[
 M_{s+1}^0-\Pi_{s+1}=(M-\Pi_{s+1})+
                 E_h(M_s^0-\Pi_s)E_p^* .                           \tag{1}
\]
Take the two-slot identity of occupied §2 against the plus
bra, divide by the common flat scalar and use the two
projected arguments as in ratio §4. The end ranges remove
the redundant projections. This proves (1) at the common
AP momenta, then in the cover limit by the integrable
pole bound. Higher paired minors give Wick's rule, also
on the projected lists. Denote the joint step by $\mathcal E_s$.
In particular it maps a fully Wick ordered product to the
coarse Wick product of the open linear images, by pairwise
cancellation of the difference of covariances. If constants
are dropped this equality holds modulo constants.

In the $T_a=-it^a$ coefficients the continuum covariances
in the formal slot convention for Wick polynomials $\Phi(v;f)$ are obtained
from
\[
 \langle A_\mu^a(x) A_\nu^b(0)\rangle_0=
 \frac{6\delta_{ab}\delta_{\mu\nu}}{4\pi^2 |x|^2},\qquad
 \langle X^a(x) X^b(0)^T\rangle_0=
 \delta_{ab}\frac{\slashed x C^{-1}}{\pi^2 |x|^4}.                  \tag{2}
\]
Use $F=dA$ and ordinary jets. In (2) $X$ is the formal
letter of occupied §1. In an ordered physical word each
spinor is $iX$, so its two-point contraction is the negative
of the displayed slot kernel. Equivalently insert each
monomial with its internal sign and apply the one overall
source-to-field conversion of jetplanes §4. Use this same
field convention in (6) on both sides. Indeed the orthonormal basis
is $\sqrt6\,T_a$ and the spin pole is that of ratio §4.
The curvature metric is analytic near zero with $H_s(0)=1$,
and the ordinary discrete derivative has principal symbol
$ip$. Thus the curl covariance differs from the degree-zero
Maxwell symbol by a remainder with derivatives
$C'_j |p|^{1-m}$ through order $m$. The spin remainder has
bounds $C'_j |p|^{-m}$ by orders §1, since the subtracted
projection is analytic. Each centered difference multiplies
by $i\sin p_\mu$. On a dyadic annulus of radius $r$ a
remainder of order $\nu$ after $u$ differences has transform
bounded by $C'_j r^{4+\nu+u}(1+r|x|)^{-6-\nu-u}$ by parts.
Sum and apply the same integrations to the omitted continuum
tail. At distance $\ge1$ the errors are therefore
$C'_j |x|^{-5-u}$ and $C'_j |x|^{-4-u}$, respectively.

## 2. Polynomial control of one step

Keep the positions of all labels projected to the current
level. An axial form at one root uses non-tree link variables
of $Y$ and the ordered formal letters of §1. For a sublist
$I$ impose the degree budget
\[
  d(I)=\sum_{i\in I}\lfloor 2w_i/3\rfloor,\qquad
                m_0=\lfloor 2k\bar w/3\rfloor.
\]
Constants are collected separately, and the octet has no
linear invariant. In its coefficient sum put weight
$\exp(\lambda(D+\sum |\xi|))$ for maximum label distance
$D$ and slot distances $|\xi|$ from the root. Sum also over
roots, writing $\|P\|_\lambda$ for this total. Write
$\mathcal C P$ for the covariant lift. Decompose each axial
link as a sum of at most $C(1+|\xi|)$ curls by sorting the
path to its base, then replace a curl by
$\sqrt{\beta_q}\log U_{\mathsf p}$ and bring all factors
to the root by the axial paths. Use the good mask on the
base ball and enlarged paths and the usual signed correction
on changes of that mask. The root and $b_s$-neighborhoods
along these paths and to the recorded labels admit cover
$\le C'_j(1+(D+\sum|\xi|)/b_s)$. Thus the actual total
cost is $\le P_q^C\|P\|_\lambda$, including the factors
$t_s\sqrt{\beta_q}$, slots and derivatives. Take $j$
large enough for the fixed degree and derivatives.

For short forms on the retained box the inverse estimate
on the weighted coefficient sum $U(P)$ with weight
$\prod(1+|\xi|)$ is
\[
 U(P)\le P_q^C \|\mathcal C P\|_1+
              P_q^C e^{-c'_j b_s}\|P\|_\lambda .                  \tag{3}
\]
Indeed differentiate in independent axial non-tree variables
at identity and read the ordered formal letter slots. Work
on the common short lift before evaluating any projected
operator. The homogeneous linear curl part recovers the
independent variables by the same strip sums. At higher
orders subtract already recovered lower-degree coefficients,
a triangular finite operation. The number of retained
directions and polynomial weights cost fixed powers of $b_s$
and the slot normalization, covered by $P_q^C$. The
remaining long coefficients, including winding lifts,
use half the exponential weight. No exceptional-branch
value or inverse band projection is used as a derivative.

For $P_{s+1}(I)$ on square-zero sources define $P_s(I)$
and new constant $c_s^0(I)$ by
\[
  \sum_I(c_s^0(I)+P_s(I))\eta_I
    =\log\mathcal E_s\exp\Big(\sum_I P_{s+1}(I)\eta_I\Big)
\]
with coefficients moved to the prescribed source order
on both sides. In a joined term distribute the root over
the incident inputs with the shares of extension §1.
Contractions remove two slots so the budget $d(I)$ holds
on every partition. Let the step kernels have rate
$2\lambda_0$ in parent units by orders §§1–3, including
the fixed-output inverse. Take
$\lambda=\lambda_0/(2(m_0+1))$, $L\ge4(m_0+1)$.
Each path to an outgoing slot or to the farthest label
in a connected Wick graph visits each input vertex at
most once. With $\Sigma$ the sum of the incoming distances
including the $D$'s and $l$ the sum of kernel lengths,
the new exponent is at most
$\lambda(m_0+1)(\Sigma/L+l)+C\le\lambda\Sigma/4+
\lambda_0 l/2+C$. Thus one retains the same rate. Sum
along a spanning tree, using the spare rate on path powers.
With $p_B=\|P_{s+1}(B)\|_\lambda$, and actual inputs
$\mathcal C P_{s+1}(B)+R_{s+1}(B)$ of errors
$r_B=\|R_{s+1}(B)\|_1$, the output satisfies
\[
\begin{split}
 \|P_s(I)\|_\lambda+|c_s^0(I)|&\le C'_j\sum_\pi\prod_{B\in\pi}p_B,\\
 \|R_s(I)\|_1+|c_s(I)-c_s^0(I)|&\le P_q^C\sum_\pi
       \left(\prod_{B\in\pi}(p_B+r_B)-(1-t_q)\prod_{B\in\pi}p_B\right).
\end{split}                                                       \tag{4}
\]
Here $c_s$ is the actual scalar before singleton subtraction.

For the second line first use the absolute marked product
of extension §2 with at least one distinguished error,
summing all anchors. Drop coefficients with any slot or
label beyond $b_s$ at cost $P_q^C e^{-c'_j b_s}$ in the
remaining product. Actual unmarked occurrences, wave
changes and forced terms cost at most $P_q^C y_q^{-1/2}$
relative to it. To see this in the connected sums of
orderstep §2, scale the unmarked occurrences by
$\sqrt{y_{s+1}}/p_s$ with $p_s$ increased for both hit
conversions and the fixed list. Their scaled hit is small
by the $w_{s+1}$ bound. Scale the marked occurrences by
their separate inverse norms times the reciprocal scale
polynomial as in extension §2. Both tree sums converge
with spare ratio $1/2$. Restore one unmarked price, or
the wave difference from orderstep (2), or the stronger
forced gain including negative failed masks. This also
pays for branch and repair changes away from the good germ.

The remaining terms are cumulants of the prescribed marks
alone. Indeed at zero unmarked activities the coefficient
of each square-free mark product in the gas is its actual
conditional joint moment on the union of the enlarged
arguments, including all crossing rows. The component
factorization on disjoint enlargements gives this identity
before taking its logarithm. At most $k$ short vertices in
a connected component read a ball of radius $C'_j b_s$.
Use the fixed-output Gaussian there. In the physical
variables the affine term in the fine logarithm is
the stationary mean plus $\beta_{s+1}^{-1/2} Z$.
**Retain the whole linear noise.** After multiplying the
curl by $\sqrt{\beta_q}$ all terms beyond
$d\mathsf A_sY'+dZ$ have either a changed scale ratio or
two small factors. The latter come from the second-order
Taylor remainder of the stationary lift, a commutator
of the link logarithms or a changed transport. Each small
factor, also when replaced by an allowed direction, costs
$P_q^C t_q(1+|Z|)$ on this box. Higher derivatives already
have at least two such directions. The scale ratio differs
from one by $P_q^C/y_q$ by orders (1) and orderstep (2)
over the $3K$ steps. Hence the error costs
$P_q^C t_q(1+|Z|)^C$ after scaling.

For the covariance use the whole marginal with crossing
rows of components §4. Undo the guards in the lifted inverse
by the inverse difference identity. The tails cost
$P_q^C e^{-c'_j b_s}$ and the change in the background
costs $P_q^C t_q$ by the fixed-output derivative estimate
used in orderstep §2. This follows also by differentiating
the gapped Hessian inverse between its two decaying factors
with the same distance weights. In each fixed moment of
the Gaussian use the covariance identity on every pairing.
Changes of the ends and rectangular contraction have the
same bound by the differentiated inverses of orders and
orderstep. Removing interior cutoffs costs
$P_q^C\exp(-c'_j S_{y_s}^2/(1+b_s)^{C'_j})$ by the
Gaussian tail with the available seed reserve. This and
$P_q^C e^{-c'_j b_s}$ are below $t_q$ after delay.
For a changed or missing line on going to the cover use
the first-line graph bound with its exponentially small
weighted tail, choosing it in the tree or using its supremum
if it closes a loop. All measures compare on the same
AP lift. Reattaching a mask on that lift changes only the
signed forced terms already estimated. At this point §1
makes the leading conditional moments independent of the
tree. In the cumulant over the tags every additional connected
term therefore contains at least one of the estimated errors.
The same quadratic remainder pays for the final covariant
lift. This proves (4).

## 3. A finite normalization matrix

At $T$ take the compact stencils of jets §2 on the actual
good masks, replacing the factors $1/t_T$ per curvature by
$\sqrt{\beta_q}$ and dropping the $h_T^{-1}$ per letter.
On a type with $n$ curvatures and $l$ spinors take its
linearized stencil first. Form the Wick polynomial by
summing over disjoint pairs with the negative flat
contractions in §1, the permutation signs and the remaining
actual stencils. Omit the constant. Use **regular** arguments
on this comparison list at $T$. A raw start could leave
the finite projection as a lower-dimensional contraction.
On one label of weight $w$ at $o$ multiply by
$M_{q,T}^{w-4}f^{(q)}(a_To)$. Denote the actual resulting
arrays by $A_s'$. At $q$ choose $e_q(v)$ by
\[
       \mathcal P\widetilde{\mathcal D}_q B_q e_q(v)=
                            \mathcal P A'_q ,
\]
where the tilded columns of jetmaps start at $T$, with
their usual initial choice. Read the profile functional
before evaluation. The finite inverse exists by jetmaps §3.
Extend $e_q$ to $E_q$ on $\mathcal V_{\bar w}$ by applying
it to each component on its profile $a_q^{|\gamma|}
\partial^\gamma f$. We prove
\[
   \|E_q\|+\|E_q^{-1}\|\le P_q^C,\qquad
   e_q(v)=\kappa_q v+O(\epsilon_q^2)|v|
      \quad\text{if }w<6\text{ even or }w<13/2\text{ odd},          \tag{5}
\]
where parity refers to the label and
$\kappa_q=(t_q\sqrt{\beta_q})^n h(j)^l$ on that type.

Indeed at entry the difference from the covariantized
linearized Wick polynomial costs $P_q^C L^{CK} t_q$ by
the clover and path expansions. Terms in the triangular
stencil solution with more curvatures carry an additional
$t_T$. By (4), in $3K$ steps the flat total norms cost
$P_q^{CK}L^{CK}$ and the errors including scalar errors
cost this times $t_q$. This follows by induction with
the number of original labels as additive degree on a
partition. The logarithm of the latter bound is at most
$C Z_q^9-\frac12\log y_q\le-\frac14\log y_q$. In particular
it is below $\epsilon_q^3$. Use the same bound with the
profile test ball at $q$ through $w$ for a single column.
Taylor tests in that ball on the descendants use polynomial
moments of the support, absorbed by the unused exponential.

The leading single form at $s$ is the Wick ordering of its
all-open image $F'_s$, modulo scalars, by §1. Compare this
image with the compact linearized representative $B'_s$
at scale $s$ with factor $M_{q,s}^{w-4}$. The open maps
send a polynomial test of weight $w'$ to $L^{-w'}$ times
its principal term plus lower degrees, by the principal
alias calculation of jets §3. With the profile monomials
of jetmaps, all strict lower readings vanish and the
reading $(w,0)$ in units of that level is
$(t_s\sqrt{\beta_q})^n h(j)^l v$ after removing the
scale factor. In the finite lifted calculation this is
up to a defect $d_s=\mathcal P\mathcal C(F'_s-B'_s)$
bounded in those units by
\[
  M_{q,s}^{4-w}|d_s|\le
  P_q^{CK}L^{CK}(t_q+e^{-c'_j b_{q-K}})=:\delta_q .
\]
Indeed omitted aliases of the relevant Taylor orders vanish,
and nonlinear curvature readings of the lift have an extra
$t_s$ or an exponentially long path. Include the powers from
converting profile units in the displayed bound.

Use the compact linearized representatives and the profile
monomials to get an **exact** right inverse $\mathcal R_s$
of $\mathcal P\mathcal C$ at the retained root. Their
triangular reading matrix before the small error is the
one of jets §2 and jetmaps §3, with inverse bounded by
$P_q^C$ in these units. The error times this inverse is
below $1/2$. Invert by the Neumann series on the finite
matrix. Put $\widehat B_s=B'_s+\mathcal R_sd_s$ and
$Q_s=F'_s-\widehat B_s$. Then
$\mathcal P\mathcal C Q_s=0$ exactly. Use the array norm
on the covariantized open terms. The open part satisfies
jetmaps (1) by its proof omitting closed and nonprincipal
terms. On compact representatives use the bound through
$w$, with a power of $P_q$ for their local units. The
two correction terms on adjacent levels cost at most
$P_q^C L^C\delta_q M_{q,s}^{w-4}$. Hence
\[
 \frac{\|Q_s\|}{M_{q,s}^{w-4}}\le
 \frac{C_j}{L}\frac{\|Q_{s+1}\|}{M_{q,s+1}^{w-4}}+P_q^C .
\]
The $L^4$ child count is included. The terminal ratio is
bounded by $P_q^C$. Consequently $\|F'_q\|\le P_q^C$.

Use (3) to contract any pair in the Wick ordering at $q$.
The covariance on two axial slots costs
$C'_j(1+|\xi|)(1+|\xi'|)$, since a link is a strip of
curls. For arbitrary disjoint pairs each slot occurs at
most once. Degree and remaining Taylor powers are fixed,
so the same extraction as in (3) with the additional fixed
powers on the retained box gives a $P_q^C$ bound. The
tail $P_q^{CK+C}L^{CK}e^{-c'_j b_{q-K}}$ is below
$\epsilon_q^3$. Every contraction lowers the constituent
count by two. Apart from the small errors, the lower columns
entering the triangular solution cannot increase this
count. Indeed apply (4) from $T$ to each compact single
column before inversion. In the flat terms only open maps
and contractions occur. Their triangular matrices preserve
the filtration by maximum count and so do their inverses.
The error in any such inverse is bounded by the inverse
difference identity with the bounds of jetmaps, hence
by $P_q^{CK}L^{CK}t_q$ with increased constants.

Thus at the same weight $e_q$ has diagonal $\kappa_q$
plus terms lowering count by at least two, including those
subtracted from lower columns, up to $O(\epsilon_q^2)$.
The remaining entries have strictly smaller field weight.
The diagonal and reciprocal cost at most $P_q^C$, so finite
nilpotent inversion and then a small perturbation give (5).
Below four factors contractions give only constants or
a forbidden linear invariant. The smallest four-factor
weights are six in even parity and $13/2$ in odd parity.
In particular the additional symmetric colour contractions
on three constituents in SU(3) do not change this threshold.

## 4. Returning to the physical columns

Take the limits of the finite matrices in (5) along one
further countable selection as in short §1. For each fixed
family of separated profiles we obtain
\[
 \left|\omega_\infty\left(\prod_i O^{[q]}
       (e_q(v_i); f_i^{(q)})\right)
   -\left\langle\prod_i\Phi(v_i;f_i)\right\rangle_0\right|
                 \le\epsilon_q \prod_i |v_i|\|f_i\|_{C^R}.         \tag{6}
\]
Here the linear free jets replace the covariant ones in
the radial coordinates. We give the remaining estimates
since the start $T$ in §3 is only a device for evaluation.

For one field on $q\le s<T$ first replace its columns with
those of the same normalization started at $T$. By jetmaps
(5) the change costs at most
$P_q^C M_{q,s}^{c_w} M_{s,T}^{-1/20}$, absorbing one factor
$L^{1/20}$ into $P_q^C$. For the comparison array decompose
$A'_s=\widetilde{\mathcal D}_s v_s+Q'_s$ with zero readings
on $Q'_s$ through $w$. At $T$ its cost is bounded by
$P_q^C M_{q,T}^{w-4}$. Under linear transfer the columns
map exactly among themselves. Project the image of $Q'_{s+1}$
as in extension (1), calling its coordinates $z_s$.
By jetmaps (1) with the child count, and choosing the ratio
for the fixed projection constants,
\[
 \|Q'_s\|+|z_s|\le P_q^C M_{q,s}^{w-4} M_{s,T}^{-1+.01}.
\]
Indeed after division by $M_{q,s}^{w-4}$ the factor is
$C_j/L\le L^{-1+.01}$. Use the tilded ordered inverses
from $v_q=B_q e_q(v)$ to obtain
$v_s=\widetilde{\mathcal L}_{s,q}v_q-
 \sum_{q\le i<s}\widetilde{\mathcal L}_{s,i}z_i$.
Thus the comparison array differs from the restarted
one by $\le P_q^C M_{q,s}^{c_w}M_{s,T}^{-.9}$ by a
geometric sum, also on the fixed profile ball. This proves
the single-label bounds of short (1) for the comparison
and the same difference estimates for total norms with
the root factor there.

The proof of short (1) now applies to the higher comparison
arrays. Subtract the two multiple-label recursions. Above
$q+K$ both are exponentially small in $M_{q,s}^{19/20}/b_q$,
even after summation of scalars. On $[q+K_0,q+K]$ each
differenced singleton has the extra factor $L^{-K/20}$
up to $P_q^C$, and the spare separation exponential pays
for all other factors in a product. A differenced multiple
term has the same gain by induction in list size and down
the levels. Below $q+K_0$ apply the finite-window and total
bounds of short §2 with this extra factor. Therefore the
integrated multiple scalars of the two experiments differ
by at most $P_q^C L^{-K/20}$.

It remains to compute these scalars for the comparison
arrays. Iterate (4) through $q-K$ at total costs
$P_q^{CK}L^{CK}$ for forms and $P_q^{CK}L^{CK}t_q$
for errors. By short (1) the omitted lower scalars cost
$P_q^C L^{-2.9K}$. By §1, applying the flat evaluation at
each level and taking logarithms, the connected coefficient
at $T$ equals the sum of flat scalar increments plus the
terminal connected coefficients of the remaining forms
over partitions. Bound each remaining form at $q-K$ by
(3) with $\mathcal CP=A'-R$. Its cost is at most
\[
 P_q^C(L^{-2.9K}+\epsilon_q^3)
             +P_q^{CK+C}L^{CK} e^{-c'_j b_{q-K}} .
\]
The exponential term is $o(\epsilon_q^3)$ by the delay.
The weighted slot bound in (3) pays all the terminal
contractions, so the terminal contribution is
$O(\epsilon_q^2)$. All these computations use source order,
converted as in short §3.

Put $\ell=L^{-2K}$. At $T$ each linearized Wick stencil
has factor $\ell^4\ell^{-w_i}$ at each site. Only cross
lines contribute to connected coefficients with at least
two labels. At physical scaled separation $|X|\ge\delta_1$
a line of combined dimension $\Delta$ between differentiated
linear factors satisfies the absolute bound
\[
 \left|\ell^{-\Delta} K_T(X/\ell)-K_0(X)\right|
                  \le C'_j \ell |X|^{-\Delta-1}
\]
by §1 and bounded shifts of the clover paths. This includes
zero entries of $K_0$. Each linearized stencil has the
specified principal symbol by jets §2 with error
$O(\ell+P_q^C t_q)$ after scaling. Telescope all lines and
vertices and use the compact separated Riemann error
$O(P_q^C\ell)$, uniform in $z_q$. The resulting connected
coefficient differs from the continuum Wick one by
$O(P_q^C\ell+\epsilon_q^3)$. Constants omitted in §3
cannot affect these connected coefficients. Singleton
expectations are already bounded by short (2) and their
Wick values are zero. Summing partitions with that formula
gives a total error bounded by
$P_q^C(M_{0,q}^{-14/5}+L^{-K/20}+\epsilon_q^2)\le\epsilon_q$
for large interior $q$, proving (6). It gives no expansion
to first order in a coupling of size $y_q^{-1/2}$.
