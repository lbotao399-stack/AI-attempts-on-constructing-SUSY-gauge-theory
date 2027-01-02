# Transport of local fields at increasing orders

## One child including the extracted scalar

Use [the placements and tests](marks.md) on the fixed
[unmarked step](step.md). Denote the one-child linear map by
$T_s$ and its emitted number by $u_s(G)$, recording that number
on the old support. The unmarked scalar is held fixed. For a
short scalar $f$ with good indicator $\chi$ use

$$
 \chi f=f(1)+\chi(f-f(1))-(1-\chi)f(1).
$$

Join the last term with the actual covering flags by
[the packing identity](marks.md). Use $D=J_s$, $j=J_{s+1}$,
$P=D-2$, $D+1$ link derivatives, $R=L_{s+1}$.
With two input cover units, any of the required finite
output reserves, and zeros below $w$ in its parity we obtain

$$
\begin{aligned}
 \|T_sG\|+|u_s(G)|&\le C_j R^{-w}\|G\|,\\
 \|P_wT_sG-R^{-w}H_wP_wG\|
 +\sum_{\substack{w'<w\\\mathrm{same\ parity}}}\|P_{w'}T_sG\|
 &\le C_j R^{-w-1}\|G\|,\qquad
 H_w|_{n,k}=(t_s/t_{s+1})^n(h_s/h_{s+1})^k .
\end{aligned}
$$

The first line extends through $D+1$ even and $D+1/2$ odd.
The second is through $D,D-1/2$. The input may also be the
raw stencil cost. We give the argument including the limiting
orders of the expansion, using the local Wilson estimates of
[November §§8,13](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf) and
[the integrated bounds](step.md).

With one occurrence fixed, all additional small unmarked
vertices have hit at most $p_s x_{s+1}^{-1/2}$. Increase their
weights to a sufficiently small inverse polynomial in
$1+b_{s+1}+S_{x_{s+1}}$ in both tree sums. Undo the increase
on the first additional one. This costs a delayed polynomial
times $x_{s+1}^{-1/2}$. The wave change costs the same by
the wave disk. Every changed good test retains the corresponding
forced or missing term. A forced input has a failed site by
assignment. The energy cost is taken once for the joined
set as in the step, not differentiated on held coordinates.
These and the tail terms cost in total at most $R^{-j-2}$
after delay, also for the extracted values. Long inputs of
cover $n\ge\lceil R^{1/3}\rceil$ use the pre-ratio bound of
the single inherited entry before the child sum, with
$R^{j+2}e^{-cn}\le n^{3(j+2)}e^{-cn}$.

For at least one contracted pair choose two of the slots and
retain both gains $\sqrt{b_R}/h_{s+1}$. The remaining slot
sum absorbs their quadratic choice count, giving
$C_jR^{-j-3}$. Each open slot costs $C_j R^{-3/2}$.
For $3k/2\ge w$ keep this enough times to pay $R^{-w}$,
using the geometric bound on the rest. Otherwise $k$ is
bounded at this order. The projected short diameter is at most

$$
 C_j\big(1+(2b_{s+1}+1)\lceil R^{1/3}\rceil/R\big).
$$

Retain attached lengths through a sufficiently small fixed
multiple of $b_s$ at the chosen ratio. Fit the common
comparison ball of radius $C_j b_s$ with all guards strictly
inside the short cover threshold of $J_s$, by choosing the
ratios for both neighboring indices in advance. Completing
the flat sums and keeping opposite tails costs
$C'_j(1+b_{s+1})^{C'_j} e^{-c'_j b_s}$. On the common good
branch use the actual root frame of [the substitution](frame.md).
Transport each slot to the old root and put the inverse on
its end. The change from flat, including positive derivatives,
is bounded by $C'_j(1+b_{s+1})^{C'_j}t_s$ by path placement.
The original full supports are still used on the other branches.

## The last derivative and the farthest moment

Use normalized logarithms. At the centered row and its first
direction use the stationary linear row with factor
$t_s/t_{s+1}$. The error there and higher sensitivities cost,
on the marginal Gaussian list $Z$ of November (13.7),

$$
 C'_j(1+b_{s+1})^{C'_j}
   \big(t_{s+1}+S_{x_{s+1}}^{-1}(1+|Z|)^{C'_j}\big).
$$

Indeed the nonlinear expansion of the predictor has a further
normalized link, the noise has size $x_{s+1}^{-1/2}/t_{s+1}$,
and derivatives on its precision gain a link factor. The
dimension of the list is polynomial in $1+b_{s+1}$ at fixed
ratio. Its moments give an error below any fixed multiple
of $R^{-j-2}$ by the delay. For each read face on the inner
range, November (13.8)–(13.9) gives linear curl
$C t_s/R^2$ plus guard tails. Along the radial segment
the commutator costs $C'_j(1+b_{s+1})^{C'_j}t_{s+1}^2$
and the noise costs $C'_j(1+b_{s+1})^{C'_j}t_{s+1}/S_{x_{s+1}}$
when the Gaussian coordinates are bounded by a fixed large
power of $1+b_{s+1}$. This stays in the regular domain.
On the complement integrate the rough estimate on the
actual domain against the Gaussian tail.

For the deterministic arguments the exponential rows of
[the history](history.md) and
[the difference proof §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_order_kernels_dec26.md)
give the $i$-difference gauge cost $C_j R^{-1-i}(1+d/R)^P$
for $0\le i\le P$ at displacement $d$. The corresponding
product of $k$ spin rows with $i$ total differences has
cost $C_j R^{-3k/2-i}(1+d/R)^P$ in the output moment, with
$d$ the farthest slot. Here a box difference replaces one
box by its two faces divided by $R$, and $j-1\ge P+1$
leaves a full box. The analytic inverses take the remaining
exponential moments, color is the identity at the flat point.
Insert the fine projection on the full flat sums first and
move it to the old coefficient. Its moments are bounded.
Near zero it factors through its restriction to the range
at zero, by inverting the constant identity block analytically.
Consequently the projected moments through degree $i$
are combinations of the polynomial tests through that degree,
also on the two raw lists.

Expand by successive unit differences through total degree
$P-1$ in the four link or $4k$ slot coordinates. Below
distance $R$ the remainder has $P$ differences and at most
$C_j(1+d)^P$ placements, including backward displacements
by shifting the forward difference. Above $R$ bound the
terms separately by

$$
 (1+d/R)^P\le 2^P R^{-P}(1+d)^P,\qquad
 R^{-i}(1+d)^i\le R^{-P}(1+d)^P\quad (i<P).
$$

Thus the degree $i$ costs $C_jR^{-1-i}$ or $C_jR^{-3k/2-i}$
in the respective input weights, and the remainder uses
$i=P$. Only one farthest moment was spent. The unit-edge
integral on polynomial one-forms has identity top and is
triangularly invertible. For a homogeneous one-form
$\mathsf p$ of degree $i$,

$$
 \mathsf p_\mu(X)=
 \frac{X^\nu(d\mathsf p)_{\nu\mu}(X)}{i+1}
 +\partial_\mu\frac{X^\nu\mathsf p_\nu(X)}{i+1}.
$$

The second term integrates to a root-fixed site difference.
In the gauge identity use this potential times $t_{s+1}$,
extended arbitrarily away from all read endpoints.
The infinitesimal vector on normalized logarithms has
this difference at zero. All its positive derivatives carry
$t_{s+1}$ by differentiating group multiplication before
dividing by $t_{s+1}$. For $m$ arguments differentiate
the identity $m-1$ times. Every term other than the
differential with this gradient costs
$C'_j(1+b_{s+1})^{C'_j} t_{s+1}$ in the input bound.
The transported slots have trivial root action. Degree zero
is entirely gradient. Degree $i>0$ leaves curvature degree
$i-1$ with weight $1+i$.

After the outer derivatives expand the old differential to
the integral remainder at **$D+1$ arguments in total**.
If already there, bound at the actual argument. This costs
$C_j R^{-D-1}$ plus the delayed errors. Earlier terms are
at identity. At zero slots the constant was extracted and
the first differential vanishes by color. With one slot
the value at flat links vanishes by color. The minimum
exponents of $R^{-1}$ for a remainder in these earlier
terms are therefore

| Slots | Gauge remainder | Spin remainder |
|---|---:|---:|
| 0 | $1+P+2=D+1$ | absent |
| 1 | $1+P+3/2=D+1/2$ | $3/2+P+2=D+3/2$ |
| at least 2 | $1+P+3=D+2$ | $3+P=D+1$ |

Two gauge remainders cost at least $2(P+1)$.
All lower polynomial terms are precisely the zero readings
on the common short sum, before taking absolute values.
This proves the first bound. For the second, remove the
compact lift of $P_wG$ using its own raw convention at a
birth. The difference uses the first bound at $w+1$.
The potential and total spin degrees tested are at most
$D-3$. Nonprincipal aliases vanish through these orders.
The principal one gives $R^{-2-r}t_s/t_{s+1}$ on the
potential of degree $r+1$ and $R^{-3/2-l}$ on a spin
polynomial of degree $l$. A derivative of a multiplier
or a change of origin lowers degree and therefore vanishes
in the lower tests of the lift. Restoring the slot weights
gives exactly $H_w$. Its inverse costs at most $2^k$ on
each type.

## Physical tests and the triangular solve

For a list of physical positions use the divided Taylor monomial
$\ell^{[\alpha]}$ about the root, the product of the displacement
coordinates in units $\rho_s$, to the indicated multi-index
powers, divided by $\alpha!$. Let $\mathcal P G$ collect
$P_{w'}G(\ell^{[\alpha]})$ for $w'+|\alpha|\le\bar w$ in
one parity. Include all profile derivatives, with the empty
list of readings below $w_0$. On the descendant hull the
diameter is at most $C(1+n)b_s a_s$ at cover $n$, by summing
the spacings. Also

$$
 R^{-1}\le\rho_{s+1}/\rho_s\le4/R,\qquad
 b_s a_s\le C H_s^{-19/20},\quad H_s=M_{0,s}.
$$

The second inequality follows from $x_s=x+B_g\log H_s$.
Expand the test about the child to degree $\bar w-w_0$.
Each input monomial of order $i$ has coefficient bounded
by $(4/R)^i$ and vanishing readings through $\bar w-i$.
Use the one-child estimate on it. The Taylor remainder
with $m=\bar w-w_0+1$ costs $C_j(1+n)^m(4/R)^m$ in the
input test norm. Indeed apply Taylor to each derivative
of order below $m$ and the direct norm to the rest.
Use $w_0$ on this remainder, or on the entire test for
$\bar w<w_0$. Spare cover absorbs the powers of $1+n$.
The common numerical monomial on all short terms permits
cancellation before the test suprema. This proves

$$
 \mathcal P G=0\quad\Longrightarrow\quad
 \|T_sG\|+|u_s(G)|
       \le C_jR^{-\max(\bar w+1,w_0)}\|G\|.
$$

Start the weight $w$ column $D^{(w)}$ at the raw lift times
the profile value. At each eligible output and parent $o$ solve

$$
\begin{aligned}
 B_s^o(f)&=R^{-4}\sum_{\substack{u\ {\rm at}\ o\\\mathrm{children}}}
           T_s D^{(w),u}_{s+1}(f)\\
 &=\sum_{\substack{w'+|\gamma|\le w\\\mathrm{field\ and\ profile\ orders}}}
 D_s^{(w'),o}(\rho_s^{|\gamma|}\partial^\gamma f)
                        M_s^{(w;w',\gamma)},\\
 P_{w'}D_s^{(w)}(\ell^{[\alpha]})&=
 1_{(w',\alpha)=(w,0)}\,1_{V_w}\quad(w'+|\alpha|\le w),
\end{aligned}
$$

where a zero block has the indicated source and target.
Use increasing field weight and, within it, decreasing level.
For a reading $(w',\alpha)$ the multiplier on $(w'',\gamma)$
vanishes unless $\gamma\le\alpha$. It then reads
$P_{w'}D_s^{(w'')}(\ell^{[\alpha-\gamma]})$, the identity
on the matching block and zero at every other equal or
greater total order. Thus solve the matrix entries in
increasing total order, with the new column entering only
by its prescribed readings. The matrix is independent of
the parent by translating its entire descendant tree with
the seam signs on both odd arguments. No translation by
one child offset is assumed at fixed parent.

Here are the bounds closing this construction. For an input
column bounded by $K(j)$, a parent monomial of degree
$|\alpha|$ translated to a child gives child degrees
$|\gamma|\le|\alpha|$ with factors at most
$C_j(4/R)^{|\gamma|}$. For positive child degree the zeros
are through $w-|\gamma|$. On the lower readings
$w'\le w-|\alpha|$ use the second one-child bound at
$w-|\gamma|+1$, giving $C_jK(j)R^{-w-2}$ after the factor.
For degree zero use that bound at $w$. Only the top constant
has a leading term. All triangular multiplier bounds now
use fixed earlier columns. With the column bounds chosen
before the ratios one obtains

$$
 \|R^w M_s^{(w;w,0)}-H_w\|\le R^{-9/10},\qquad
 R^w\|M_s^{(w;w',\gamma)}\|\le R^{-9/10}
 \quad ((w',\gamma)\ne(w,0)).
$$

Indeed each error after rescaling is a pre-ratio constant
times $R^{-1}$. The inverse of the top block costs at most
$2R^w\|H_w^{-1}\|$. In the full norm split the constant
into the compact lift and its difference, using the next
power on the latter. Positive test degrees and the remainder
gain the same extra power by the first one-child estimate.
The child **average** costs at most the maximum. Hence

$$
 R^w\|B_s^o\|\le C_j(1+K(j)/R),\qquad
 \|D_s^{(w)}\|\le C_j^*
  (1+K(j)/R+K(D)R^{-9/10}).
$$

Here $C_j^*$ is independent of the $K$'s, since the lower
matrices already have the displayed small bound and
$w'-w_0+1+|\gamma|\le w-w_0+1$. Take $K(i)$ above the
raw costs and $4\max(C_i^*,C_{i+1}^*)$. Then enlarge each
ratio for both possible outputs. Inverting after subtracting
the lower matrices proves the required readings and closes
the induction even at an immediate order change.

The span of the lower columns with allowed profile derivatives
is invariant inductively. Its complementary kernel of readings
with the top constant deleted is invariant by
[the triangular change](marks.md). The projection along
that kernel is unique. On the remaining part the top test
equals its unprojected test. Thus the top matrix and its
inverse intertwine the cyclic action. The lower matrices
do so by taking coordinates of the projection. This also
proves equivariance of the full reading projection on a
diagonal. The construction of a lower weight never uses
a higher weight.

## Ordered inverse on a diagonal

On the direct sum over $(w,\gamma)$ for the positions of
$I$, $w+|\gamma|\le\bar w$, use maximum norm. The map
$\mathcal D_s$ on that summand is the column on the
diagonal restriction **after** $\rho_s^{|\gamma|}\partial^\gamma$
on the separate arguments. Let $\pi$ add profile indices
over positions axis by axis. Reading $(w',\alpha)$ on this
column is zero unless $\gamma\le\alpha$, and otherwise
uses the divided monomial of index $\pi(\alpha-\gamma)$
times $\pi(\alpha-\gamma)!/(\alpha-\gamma)!$. Hence
$\mathcal P\mathcal D_s$ is unit triangular. Both it and
its inverse and the lift have pre-ratio bounds by the
test calculation and finite dimension. Under the same
child average the new matrix is

$$
 (\mathcal M_s v)_{w',\alpha}=
 \sum_{\substack{(w,\gamma),\ \gamma\le\alpha,\ w'+|\alpha-\gamma|\le w\\
                         \mathrm{field\ and\ profile\ orders}}}
 \left(\frac{\rho_{s+1}}{\rho_s}\right)^{|\gamma|}
 \frac{\pi(\alpha-\gamma)!}{(\alpha-\gamma)!}
 M_s^{(w;w',\pi(\alpha-\gamma))}v_{w,\gamma}.
$$

Here $\gamma\le\alpha$ is componentwise, and $w$ ranges
over eligible fields. Factor
$R^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$ from each **column**.
The remaining matrix differs from the block diagonal $H_w$
by at most $C_jR^{-9/10}$. Its inverse costs at most
$2\max_w\|H_w^{-1}\|$. The inverse factors on the left
are at most $R^{\bar w}$. For the actual sum over children
use, with $M_{i,s}=a_i/a_s$,

$$
 \mathcal L_{s,i}=M_{i,s}^{-4}\mathcal M_{s-1}^{-1}
                              \cdots\mathcal M_i^{-1}.
$$

Compare two starts $N$ and $t<N$ on the same unmarked
law. Write $\Delta$ for the second minus the first and
$\omega_s=M_{s,t-1}^{-1/20}$ for $s<t$. At $t-1$ take the
separate bounds. Below this align the original supports,
old arguments and tests with zero entries and the signed
packing identity. The centered child sites are actual fine
sites by odd refinement. The difference has zero full
readings, so $R^w\|\Delta B_s\|\le C_jR^{-1}
\|\Delta D_{s+1}^{(w)}\|$, also in the output readings
with spare cover. Subtract the triangular equations in
solution order. Each difference of an earlier column has
an off-top multiplier. Multiplying the remaining column
equation by the second inverse gives

$$
 \|\Delta D_s^{(w)}\|+
 R^w\max_{w',\gamma}\|\Delta M_s^{(w;w',\gamma)}\|
 \le C_j\left(R^{-1}\|\Delta D_{s+1}^{(w)}\|
      +R^{-9/10}\max_{w''<w}\|\Delta D_s^{(w'')}\|\right).
$$

Take the empty maximum zero. Choose $A_i$ covering the
two starts at each allowable neighbor and then require
$C_j(R^{-19/20}A_j+R^{-9/10}A_D)\le A_D$.
The bound is $A_D\omega_s$ by the same two inductions.
For the diagonal version use the inverse difference
identity on the scaled matrix. Choose $R^{1/(100j)}$
above both resulting pre-ratio constants through list
length $j$. Then

$$
\begin{aligned}
 \|R^{-4}\mathcal M_s^{-1}\|&\le R^{\bar w-4+1/(100j)},\\
 \|R^{-4}\Delta(\mathcal M_s^{-1})\|&\le
               R^{\bar w-4+1/(100j)}\omega_s,\\
 \|\mathcal L_{s,i}\|&\le C_{\epsilon,I}M_{i,s}^{\bar w-4+\epsilon},\\
 \|\Delta\mathcal L_{s,i}\|&\le C_{\epsilon,I}
                  M_{i,s}^{\bar w-4+\epsilon}\omega_s \quad(s<t).
\end{aligned}
$$

For the last two estimates all but finitely many added
exponents are below any fixed $\epsilon>0$. The fixed
earlier factors are counted once. Telescope the product
without commuting factors. The extra sum is at most
$\omega_s/(3^{1/20}-1)$. This proves the two-start estimate
on the varying schedule. It permits no arbitrary finite
renormalization of one start relative to the other.
