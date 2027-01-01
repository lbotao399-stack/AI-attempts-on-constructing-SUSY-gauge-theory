# A single gauge for transmission of physical fields of arbitrary fixed weight

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the original adjoint SU(2) theory,
one massless Majorana field, four antiperiodic spin signs, periodic
links and trivial center background. In
[Integration §§5–6](../overlap_adjoint_20261205/overlap_order_integration_dec26.md)
and [Fixed marks §4](../overlap_adjoint_20261205/overlap_order_marks_dec26.md)
a leading term must be estimated **before** counting $L^4$
positions. Here we give a direct derivation for the gauge
arguments on the regular principal occurrence. A single actual
site gauge removes every longitudinal polynomial of the
incoming potential at once. This also permits a second-order
noise error in the estimate with the highest available
derivative. There is no use of gauge fixing in the outer
integral in this argument.

## 1. The principal occurrence

Use $D\ge5$, $P=D-2$, $R=D+1$ and
[Step §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
at the incoming index, including at a change of index.
The scalar estimate below also works at $P=2,R=6$.
Let $y$ denote the finer comparison level in coupling
units, $S=\exp((\log\log y)^2)$, $g=y^{-1/2}$,
$t=gS$, $t'$ the next scale with $t'/t\le2$.
Write $b$ for the output cover radius. Use $C$
for constants fixed before the ratio $L$ and $C_L$
for constants allowed after it, including a fixed slot
weight when needed. All derivative orders and moment
powers are fixed before this ratio.

At a fine anchor $o$ use a regular input on a lift
of cover $n$ with $n^3<L$. Include all the potential
arguments and the indicator extension at incident
faces. For finitely many open slots keep the path
portion in the aligned short calculation of
[Inherited §3](../overlap_adjoint_20261205/overlap_occupied_inherited_dec24.md).
At the fine end transport each slot to $o$ with the
inverse on its outgoing kernel, using its actual spin
sign. Retain the extra paths, tests and reads on the
original principal guards. The resulting tensor is
invariant under fine gauges fixing $o$. It is covariant
at $o$ under other fine gauges. Use the same transformation
on all its slots. The end kernels still use their
original slice arguments.

The linear transfer is taken on the actual mean
$\bar a=-T_0^t j$ from [Windows §4](window-floor.md)
and $U=\exp(\bar a+gZ)\overline V$ on active links.
The tree links are one. Use the symmetric covariance
$C_{\rm win}$ and one marginal $y C_{\rm win}[I,I]/\beta$
on all the inspected coordinates. The interior profile
in $Z$ is even and independent of the output directions
at fixed $Z$. This is exactly the isolated term
[Inherited (2)](../overlap_adjoint_20261205/overlap_occupied_inherited_dec24.md),
before the flat coefficients are summed over positions.
The choices are regular with no seed in their specified
neighborhoods. Both occupied references and the raw
field agree on the required guarded arguments. Tails
of the attached expansion and all changes of predicates
must be kept separately. These restrictions do not
apply to an arbitrary occurrence in a connected product.

Write $\widehat F(u)$ for the transported input on
$\exp(tu)$, and let $M_F$ bound its coefficient
and the prescribed normalized left derivatives
through $R$ before the extra transports. Include
the given support, slot and position weights
externally. With the outer gauge and Gaussian
variables as above we prove the following estimates.

* For a scalar with zero value at flat and with
  Hessian zero on affine pairs, the value and all
  normalized output derivatives through $R$ after
  integration in $Z$ cost at most
  \[
     M_F\{ C L^{-5}+C_L(1+b)^C(t+S^{-2})\}.                         \tag{1}
  \]
* For a tensor carried to its anchor, the cost of
  replacing it by its flat value inside the same
  integral with flat end factors is bounded by
  the same expression with $L^{-2}$ in place
  of $L^{-5}$, before the end gains. This
  includes the one- and two-slot cases.
* For a general marked reading one can keep all
  radial curvature arguments down to polynomial
  degree $P-1$ in the potential, with the
  individual costs $C L^{-2-j}$ for curvature
  degree $j$. The remaining deterministic
  direction costs $C L^{-1-P}$. In applying the
  Taylor polynomial of total degree below $R$
  the other error in the integrated coefficient
  costs at most
  \[
       M_F\{ C L^{-2R}+C_L(1+b)^C(t+S^{-2})\}.                      \tag{2}
  \]
  All three statements allow fixed conditional
  tree choices. The output derivatives are in
  complete normalized directions, including
  ordered mixed lists, and use no derivative
  of the input of order $R+1$.

The flat end factors in this statement have
their own weighted bounds. Their actual short
corrections including the inverse transports
cost $C_L(1+b)^C t$ by [Rooted germs §5](rooted-germs.md)
on the small chart or the real derivative
estimates of [Spin history §4](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
on the guards. Constants in front of the leading
powers in (1)–(2) never include this polynomial.

## 2. Weighted finite differences and the site transformation

Fix an output axial gauge based at the parent of
$o$ at the evaluation point. Hold this gauge,
and the corresponding rotation of $Z$, fixed
during differentiation. Write $B$ for the output
link logarithms in this gauge. Extend from the
whole agreement region of
[Remote response §§3–4](remote-response.md)
by a fixed cutoff. The coarse potential divided
by $t'$ has size $C(1+d')$ and each first
normalized variation divided by $t'$ has size
$C(1+d')^P$ at coarse distance $d'$. The first
bound follows by sliding one appended edge
along the axial path and using its own length.
For the second use the bounded first derivative
of the log chart in the fixed gauge. All
higher derivatives of $B$ are bounded by
$C_L(1+b)^C t^2$ on this short region. The
lift fits after the period delay, including
all fixed enlargements. The cutoff for the
linear formula is only an evaluation device.

Let $A$ be the unrooted fine response and put
$Y=A B/t$. Work with the norm
$\|f\|_P=\sup_e |f_e|/(1+d(e,o))^P$
on the required fine coordinates and the
same norm on a containing lifted box when
forming differences. For $Y$ and any first
direction the forward differences satisfy
\[
       |\nabla_f^\alpha Y(e)|
       \le C L^{-1-|\alpha|}(1+d(e,o)/L)^P,
                          \qquad |\alpha|\le P.                      \tag{3}
\]
Indeed in [Schedule comparison §3](schedule-comparison.md)
each difference multiplies an alias by at most
$C(1+|l_i|)/L$ in that direction. The column
bounds sum these powers through $D-2$ and
give exponential rows in coarse distance.
The triangle inequality from $o$ transfers
the coarse weights into those rows. This
proof includes crossing a cell face in a
fine difference. Differencing only a cell
phase with fixed offset would miss that case.

Take the discrete Taylor polynomial of degree
less than $P$ at $o$ using the forward differences.
For $d\le L$ successive one-dimensional
telescopes give a remainder at most
$C L^{-1-P}(1+d)^P$. One proof uses
$T^m=1+\sum_{i=0}^{m-1}T^i(T-1)$ for
$m>0$ and the negative sum from $m$ to
$-1$ for $m<0$, iterating up to the
remaining order in each direction. Here
$T$ is a unit shift. There are at most
$C_P(1+d)^P$ terminal differences of
total order $P$ and they use distances
at most $d+C_P$. For $d>L$ bound the
value in (3) and each polynomial
$C L^{-1-j}(1+d)^j$ separately in
$\|\cdot\|_P$. They give the same
$C L^{-1-P}$ bound. This step avoids
one extra moment of the displacement.

View this polynomial as unit-edge integrals
of a polynomial one-form, using coordinates
relative to $o$. Indeed on monomials in a
single component, integration along that
component has identity top part with only
lower-degree modifications. The inverse
has fixed finite coefficients. The
homogeneous one-forms $p_j$ of degree $j$
therefore have coefficients bounded by
$C L^{-1-j}$, including contributions
from higher degrees. Write
\[
 \chi(x)=\sum_{j<P}\frac{x^\mu p_{j,\mu}(x)}{j+1},\qquad
 H_\mu(x)=\sum_{1\le j<P}
                    \frac{x^\rho (d p_j)_{\rho\mu}(x)}{j+1} .
\]
Euler's identity gives $\sum_j p_j=H+d\chi$.
In particular $\chi(o)=0$. With $\mathcal I$
denoting integration along a positive unit
edge and $d_0$ the site difference, this is
the exact decomposition
\[
       Y=d_0\chi+\mathcal I H+R_*,\qquad
       \|R_*\|_P\le C L^{-1-P}.                                    \tag{4}
\]
All these maps are linear in $B$. The bound
for the component of $\mathcal I H$ issued
from $p_j$ is $C L^{-1-j}$ in that norm.
Its curvature $d p_j$ is closed of degree
$j-1$. The $j=0$ term is removed completely.

Use $\phi$ of Remote response §2, so
$A_T B=A B+d_0\phi$ is the tree response
in physical units. Extend $\phi,\chi$ as
site functions agreeing at every inspected
endpoint of this nonwrapping lift, and use
one fine gauge
\[
             h_x=\exp(t\chi(x))\,\exp(\phi_x).
\]
The extension does not assume that the
polynomial is periodic. The ordinary
transformation law at $o$ involves
$\exp(\phi_o)$ only and is undone there
if necessary. On the required box
$\phi$ and $t\chi$ have size at most
$C_L(1+b)^C t$, also for each positive
ordered derivative through $R$. This
follows from (3), the tree paths in
$\phi$, and the exponential rows in
Remote response. The root rotation
and inverse thus differ from one by
this amount. In particular they need
never be applied as a gauge change to
the conditional probability measure.


## 3. One radial path on the protected calculation

Put $u_e=t^{-1}\log(h_x U_e h_{x+\mu}^{-1})$.
For fixed actual tree choices and on the
interior profile, Remote response (4) and
the copied-link identity give
\[
 \begin{split}
 u &= X + S^{-1} Z_{\rm act} + e_0,\qquad
             X=\mathcal I H+R_*,\\
 \partial u&=\partial X+e_1,\qquad
 \partial^i u=e_i\quad(2\le i\le R),\\
 \|e_i\|_P&\le C_L(1+b)^C t(1+|Z|)^C .                              \tag{5}
 \end{split}
\]
$Z_{\rm act}$ is zero on tree coordinates.
In the first-order product of exponentials
the deterministic fine field is $A_T B$.
Subtract $d_0\phi+t d_0\chi$ from it to
obtain $tX$. This holds also on a tree
edge because $A_T B$ is zero there.
The linear noise in this fixed frame has
no direction derivative. Every other
product in the log costs at least two
physical powers of $t$, with polynomial
factors as indicated, since $g\le t$.
A positive derivative of such a product
does not remove a power of $t$ in the
normalized directions. In higher
derivatives the linear part of $B$
also has two such powers. Exponentially
small window errors fit since $e^{-c_L b}\le t$
after delay.

For completeness, the path $\exp(stu)$
with $0\le s\le1$ lies in the old good
domain on the inspected coordinates.
The deterministic linear curl is that
of $A B$, since both subtracted gradients
have zero curl. By Remote response (1)
the inner curl is bounded by
$C t'/L^2+C_L(1+b)^C(t^2+te^{-c_L b})$,
using the actual buffer to the cutoff.
The noise contributes at most $C\delta_L t$
on the profile $|Z_e|\le\delta_L S$ at
all tested coordinates. In this estimate
one uses directly $|g Z_e|\le\delta_L t$
in the analytic remainder, so the
physical error in the log and the
plaquette product costs $C_L(1+b)^C t^2$
uniformly there. Radially the curl
can only decrease and the latter
bound still holds. Choose $L$ first,
then the small profile radius and
the delay to make the sum strictly
below $t$. The logarithms themselves
are $C_L(1+b)^C t$. If using a larger
protected cutoff, intersect first with
this smaller even profile and estimate
the difference by the Gaussian tail,
retaining the original tests. This
argument concerns the fine coefficient
on its regular plaquette domain. It
does not assert that the trial radial
configuration is an output of the
predictor or has the original hard
branch outside the read list.

## 4. Taylor comparison at the last derivative

On the radial segment the ordinary log
differentials of $\widehat F$ through $R$
in arguments of norm at most one cost
$C_R M_F$. To see this, a first differential
of the link exponential gives a left
velocity bounded by $Ct(1+d)^P$. A higher
differential or a differentiated left
velocity of order $k\ge2$ costs at most
$C_k t^k (1+d)^{kP}$. Divide by the input
direction weight $t(1+d)^P$. The remaining
factor is bounded by one after delay on
the short hull, since $d\le C_L(1+b)^C$.
The chain rule uses whole directions in
the input norm, with no sum of this bound
over the sites. For an extra transporter
each positive derivative costs
$C_L(1+b)^C t$ by direct path expansion.
For the undifferentiated transport use
unitarity. These conclusions allow
fixed-dimensional color blocks throughout.

For the absolute moments of the complex
marginal use [Adaptive reads §§1 and 4](adaptive-read.md)
on this one guarded list. Its dimension
is at most $C_L(1+b)^C$, more precisely
$C_L(1+b)^4$ for the short ball and its
fixed enlargements. The absolute mass is
at most $\exp(C_L(1+b)^4/(1+\log y)^{60})$,
hence at most two after the delay. Every
fixed moment of $1+|Z|$ costs at most
$C_L(1+b)^C$. A derivative on this marginal
at fixed $Z$ costs an additional $t$ times
such a polynomial, because every positive
derivative of its covariance does. The
profile is fixed in these coordinates.
Replacing its integral on a deterministic
term by one costs $C_L(1+b)^C e^{-c_L S^2}$
by an ordinary Gaussian union bound. For
odd terms keep the even profile in the
integral.

Take $i\le R$ ordered derivatives. Terms
with a density derivative, a higher
sensitivity of $u$, a differentiated
additional path, or an error in any first
sensitivity cost $C_L(1+b)^C t M_F$
after integration by (5). In the remaining
term use $D^i\widehat F(u)$ on the $i$
actual linearized directions $\partial X$.
For $i<R$, Taylor expand this differential
at zero through degree $R-i-1$. The
integral remainder uses only $D^R\widehat F$
on the proved radial path. Its absolute
value costs
\[
 C_R M_F \|\partial X\|_{\max}^i
       \big(\|X\|_P+S^{-1}|Z|+\|e_0\|_P\big)^{R-i} .
\]
For $i=R$ use the bounded actual differential
with the last factor omitted. Each of
$\|X\|_P,\|\partial X\|_{\max}$ costs at
most $C L^{-2}$ by (4). Using
$(a+b+c)^j\le 3^j(a^j+b^j+c^j)$ on
the product of all $R$ argument bounds
gives (2), since $R\ge2$. In particular
there is no term of size $S^{-1}$ times
an uncontrolled variation of $D^R\widehat F$.
One can keep the smaller error $S^{-R}$
in this remainder alone.

In the finite polynomial every occurrence
of $e_0$ has the earlier $t$ gain. Every
term with one noise occurrence is odd in
the whole list and integrates to zero.
All terms with at least two noise occurrences
have cost $C_L(1+b)^C S^{-2}M_F$. No
unconditional independence between different
coordinates of $Z$ was used. We are left with
exactly the deterministic Taylor expression
of degree below $R$ in $X$ and its first
directions, with the stated error.

For a scalar, color invariance forces the
first differential at zero to vanish on
each link. At degree two the only component
with both arguments of cost $L^{-2}$
comes from $\mathcal I H$ with $j=1$
in both slots. These are affine one-forms
integrated on edges and hence affine link
arrays. Their pairing vanishes by hypothesis.
Every other quadratic has cost $C L^{-5}$
and every term of degree at least three
has cost $C L^{-6}$ or smaller. This
proves (1) also for mixed output derivatives,
without identities for the cubic and quartic
on constant potentials. For the transported
tensor use its first possible nonconstant
term of cost $C L^{-2}$, giving the second
claim. This proves §1.


## 5. Effect on the marked bounds

For the unmarked scalar with its actual short
value and affine Hessian removed by
[Step §3](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md),
the $L^4$ preimages in (1) leave $C/L$.
The two-slot *change* of the transported
tensor likewise leaves
$C L^4 L^{-3}L^{-2}=C/L$, using the two
open end sums of Spin history §3. For the
two-slot constant use the separate projected
zeroth and first moment cancellations and
the two distance regimes of Integration §6.
There is no per-placement bound of $L^{-2}$
on a nonzero constant. At every fixed index
$(1+b)^a(t+S^{-2})\to0$ for every fixed $a$.
The harmless post-ratio factors therefore
do not enter the choice of the leading
contraction constant.

For a marked tensor keep the anchor fixed.
Use the common short ball, including one
choice of axial frame and of extension
for the comparison arguments on the whole
aligned sum. Its omitted full-row tails
have exponential cost by (3) with the
buffer of Remote response. A derivative
of a slot transport at identity leaves
a $C_L(1+b)^C t$ error, so the remaining
expressions at identity use exactly the
old tensor with the projected polynomial
arguments of [Fields (1)–(3)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md).
In particular no $d_0\chi$ argument
remains. To identify the slot polynomials,
sum the physical flat kernels first using
the input projection on the band of each
slot. A shift of a projected kernel by
a polynomial is read by differentiating
its symbol at zero on the cover. The
projection is analytic there by Spin
history §2. Each derivative of a frame
multiplier reduces the degree borne
by the slot. All the lower readings of
the same parity must therefore vanish
together. This argument takes no derivative
in a discrete antiperiodic mesh.

For clarity, the end Taylor remainder of
order $P$ at $k$ open slots has cost
$C_k L^{-3k/2-P}(1+d)^P$ in the output
moment norm, with $d$ their maximum fine
distance. For $d\le L$ use (3)'s telescoping
argument on the product with the end
difference bound of Spin history §3.
For $d>L$ the unexpanded product costs
$C_k L^{-3k/2}(1+d/L)^P$, and each
subtracted polynomial of degree $j<P$
costs $C_k L^{-3k/2-j}(1+d)^j$.
The input pays $(1+d)^P$ only once.
The spin line is used in full before
taking absolute bounds on the lifted
remainders.

With $P=D-2$, each deterministic potential
remainder costs $L^{-(D-1)}$ up to a
constant. If $k=0$ it comes with another
argument of weight at least two, after
extracting the scalar. If $k=1$ the slot
costs $L^{-3/2}$ and there is no invariant
one-slot value at flat. If $k\ge2$ the
slots already cost $L^{-3}$ or better.
The end remainder for $k=1$ is multiplied
by at least one argument of weight two,
and for $k\ge2$ its own order is at least
$D+1$. Thus these bounds reach the last
admissible weight $D+1$ in even parity
and $D+1/2$ in odd parity. Every remaining
polynomial has the sum of the specified
curvature and slot weights, so vanishing
of the complete readings below $w$ gives
the principal bound $C_A L^{-w}$ of
Fields (8). The coefficient in (9) uses
the independent flat alias calculation
of Fixed marks §4.

This supplies the small-support gauge
comparison both for the unmarked reset
and for a physical marked insertion.
A pair that contracts internally, a
large input support, a failed guard and
an additional connected occurrence each
have their own bounds. In particular
(1) alone is not the integrated step
or its physical volume limit.
