# One family of local field readings and their ordered inverse maps

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Theorem 8.1, §§13, 16.1, 48, 118–120
and (126.4)–(126.17) with the stated
hypotheses of these estimates. We work
in the second integration of Common
schedule, dropping its superscript.

* [Common schedule §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Tangent §§1–2](overlap_schedule_tangent_dec26.md)
  **ffd0ec4dda00d0dd630947703869f086a53e975a**.
* [Fields (1)–(19)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Fixed kernels §§1–3](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Fixed marks §§1–6](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Fixed vacuum §3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Step (5)–(12)](overlap_composite_step_dec25.md)
  **00e1f47fca40616f1b903db9a731aa1e24dd7e00**.
* [Tests §§1–3](overlap_division_tests_dec24.md)
  **91e6fc7d795a6984db065e1c4855a78dffcd575b**.
* [Inverse §§1–3](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Comparison of starts §§1–3](overlap_division_matching_dec25.md)
  **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**.
* [Birth §§1–3](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Frame §2](overlap_composite_five_dec25.md)
  **887396f0de5db114c2be7fd4cd506b53b65eb821**.

## 1. Which maps are shared

At every level $s$ retain the full
$SU(2)$ invariant space $V_w$ of Fields
(2) in weight $w$, for $w\le J_s$ even
in parity or $w\le J_s-1/2$ odd in
parity. Here $w$ is the engineering
dimension. The parity is that of $2w$.
The identity is separate and $w_0$ is
the lowest positive weight in the
given parity, three or $7/2$. As in
Fields §1, a type has $n$ curvature
arguments of respective degrees $r_i$
in radial gauge and $k$ spinor
arguments of degrees $l_i$. Its weight
is
$$
  w=\sum_{\substack{1\le i\le n\\\mathrm{curvature\ arguments}}}
         (2+r_i)
    +\sum_{\substack{1\le i\le k\\\mathrm{spinor\ arguments}}}
         (3/2+l_i).
$$
A derivative of a field is not discarded
in the radial coordinates. They contain
the Taylor series of all ordered covariant
derivatives, since on a radial germ the
undifferentiated connection vanishes at
the root and differentiation of the
connection at any order uses precisely
the potentials of Fields (1). Products
from differentiating a connection have
the same weight. In particular antisymmetric
ordered derivatives retain their curvature
commutators. No field equation is used.

Use Fields (3)–(5) with $h_s,t_s$ for
the weights, the current projection of
Spin history and cutoff $\lceil L(J_s)^{1/3}\rceil$
for the short labels. Write $P_w$ for that
reading. Fix once for each weight the
choice of a right inverse in Lemma 2 there,
with the indicated signed permutation
average. It respects the number of slots.
Its dependence on the level through the
triangular solution and weights is as in
that lemma. At a raw start $t\le N$ use
the ordered letters on the left of the
integrated ket of Birth §§1–2. At $t=N$
there is no mask on the raw physical
stencils. At $t<N$ retain the specified
tests. Use the same alignment and averaging
of all marked placements on the full
lists, including the changes of indicators,
at each step, before testing a particular
dimension or degree. Use the fixed-order
choices with the largest orders needed at
that step and the support rule of Fixed
marks §§2–3. They do not depend on the
vector, its profile, or other insertions
absent from the term. The averaging of
the anchor in a product is over its own
incident labels. In particular column
construction for a single label will be
identical in all words.

Take a single physical test length at
each resolution,
$$
       \rho_s=b_s^2 a_s,\qquad
       \frac1L\le\frac{\rho_{s+1}}{\rho_s}
                 =\frac1L\left(\frac{b_{s+1}}{b_s}\right)^2
                       \le\frac4L,\qquad L=L_{s+1}.               \tag{1}
$$
This is a length in a norm, not the
width of a smearing of an insertion.
Here $b_s=\lceil(\log x_s)^2\rceil$
as in Integration. Use the complete
test norm of Step (5), summing ordered
partial derivatives with weight $\rho_s$
per derivative and using the box hull of
all descendants, with the spin transitions.
For a single column of weight $w$ use
$j_w=w-w_0+1$ derivatives. On a finite
set $I$ of positions allow $D+1$ per
position with $D$ fixed large enough for
the readings being taken. The test
supremum is inside the coefficient sums.
At a change of observation order the
same array can be tested with more
derivatives required of the profiles,
since that decreases the supremum.
A bound will only use the needed
derivatives, even if the allowed link
order at that level is larger.

For a multi-index $\alpha$ on positions
and axes take the Taylor monomials
$\ell^{[\alpha]}$ of Fields (11) at the
assigned root, with (1). Let
$\mathcal P G$ consist of the readings
$P_wG(\ell^{[\alpha]})$ with
$w+|\alpha|\le\bar w$, including **all**
profile derivatives. The diagonal map
$\mathcal D_s$ and the coefficient
space $\mathcal V_I$ will be those of
Fields (16). There is no such coefficient
space for $\bar w<w_0$. Use $C_j$ for a
finite bound chosen before $L(j)$ at
$j=J_{s+1}$, also allowing the neighboring
orders. Constants of this kind may be
chosen for all dimensions through $j$
and numbers of positions through $j$.
Arbitrary fixed larger lists on the
finitely many earlier levels will not
need an inverse there.

## 2. A linear estimate including the last allowed weight

Let $D=J_s$, $P=D-2$, $R=D+1$. For a
prescribed child use the linear step $T_s$
with its extracted scalar $u_s$ of Fixed
marks (2). The bounds below have input
cover exponent two and any of the prescribed
finite output reserves $A$ of Integration,
including an extra unit for a subsequent
reading. Allow a raw input with its stencil
cost on the first step as in Inverse §1.
If $G$ has zero readings below $w$ in
its parity, then
$$
 \begin{split}
   \|T_sG\|_A+|u_s(G)|_A
                &\le C_j L^{-w}\|G\|,\qquad w\le D+1,\\
   \|P_wT_sG-L^{-w}H_wP_wG\|
           +\sum_{\substack{w'<w\\\mathrm{same\ parity}}}\|P_{w'}T_sG\|
                &\le C_j L^{-w-1}\|G\|,
       \qquad H_w\big|_{n,k}=
           (t_s/t_{s+1})^n(h_s/h_{s+1})^k .                     \tag{2}
 \end{split}
$$
The second line is for $w$ eligible at
the output level. We first give the proof
on numerical arrays, including the
dependencies of these constants.

**Reduction.** Apply Integration §2 with
one distinguished occurrence. At both
ends use $h=h_{s+1}$ in the majorant,
and $(P,R)$ on the old input, bounded
by its actual orders. A raw stencil is
bounded in those orders by Fixed marks
§2. Its bad piece at the physical start
costs $C_j t_N^{-n}$ on the compact
arguments and gains $\exp(-c'_j S_N^2)$
at a failed site. For the intermediate
start use its defining indicator. All
estimates of Fixed marks §3 up to (2)
are single step estimates. For clarity,
the ratio in the rooted sum (1) there is
$4(2b+1)^4 B$ for the additional hit
$B$ and current cut radius $b$. The
polynomial cost of moving a derivative
anchor has degree at most $P(R+1)$ in
one plus the joined diameter. Each
additional unmarked interaction costs
a scale polynomial times $x_{s+1}^{-1/2}$
after paying for hits. Increase its
weight until the geometric ratio is at
most $1/2$ and undo the increase on the
first such interaction. Include changes
of the wave and the signed differences
from the common indicator by the same
argument, the latter with their assigned
flags. Thus the nonprincipal gain with
fixed-ratio constants is below $L^{-j-2}$
by Integration (3)–(4), also for extracted
values and on the actual exceptional
arguments. No derivative of a held hard
argument is used.

For a long input of cover $n\ge
\lceil L^{1/3}\rceil$ use
$L^{j+2}e^{-c n}\le n^{3(j+2)}e^{-c n}$.
Here one uses the one-occurrence absolute
bound of Integration §2 before any short
zero, with spare cover. For one or more
contracted pairs take out the two gains
$\sqrt{b_L}/h$ of one of them, paying
for its two choices by the geometric
gain of the remaining slots. The cost
is at most $C_j L^{-j-3}$. The ordinary
open cost $(C_j L^{-3/2})^k$ suffices for
$3k/2\ge w$. The rest have bounded $k$.
In the short calculation keep the
prescribed paths and tests in a common
lifted ball of radius $C_j b_s$, as
in Fixed marks §4. Indeed the old
projected diameter is at most
$$
 C_j\left(1+(2b_{s+1}+1)\lceil L^{1/3}\rceil/L\right).
$$
One can restrict the attached lengths
to a sufficiently small multiple of
$b_s$ and complete the flat sums with
their opposite tails. The losses are
$C'_j(1+b_{s+1})^{C'_j}\exp(-c'_j b_s)$.
Take the cover of this common ball,
including the fixed guard in that
argument, **strictly below**
$\lceil L(J_s)^{1/3}\rceil$. The needed
number of balls is bounded before either
ratio. At each outgoing index impose this
for both incoming choices. Similarly
the stencils (4) of Fields fit strictly
inside the applicable short cutoff.
Long terms and the indicator corrections
are kept in their original estimates
even if their parent is short.

**Expansion.** The actual gauge row has
Theorem 8.1 at these orders by Stationary
history §2. The flat occupied rows have
Spin history (7), their alias zeros
and their analytic frames there. Use
Fixed marks (4)–(7) with $t=t_{s+1}$,
$t'=t_s$. More explicitly the discrepancy
in the normalized fine logarithm and its
first derivatives from the linear row
with factor $t'/t$, and the higher
variations, cost
$$
 C'_j(1+b_{s+1})^{C'_j}
     \big(t_{s+1}+S_{s+1}^{-1}(1+|Z|)^{C'_j}\big)
$$
with the Gaussian list $Z$ of November
(13.7). This also pays for changing ends
and transporting slots to the old root,
with a first positive derivative on
a change of transport. After Gaussian
moments the displayed error and all fixed
polynomial losses here are below $L^{-j-2}$
by delay. The radial segment of Fixed
marks §4 is in the regular domain on
the inner range by the curl gain $L^{-2}$
of (13.8)–(13.9), with the commutator
and noise bounded by the same small
errors in units of $t$. The complementary
part uses the Gaussian tail on the actual
domain. No extension through a failed
decision is required.

For the deterministic arguments use
successive differences up to $P$ at the
input root. The degree $i<P$ one-form
costs $C_j L^{-1-i}$ and the remainder
$C_j L^{-1-P}$ in the direction norm.
For $d\le L$ this uses $P$ differences
and $(1+d)^P$ placements at distance
$d$. For $d>L$ bound both the row and
the polynomial separately using
$(1+d/L)^P\le 2^P L^{-P}(1+d)^P$ and
$L^{-i}(1+d)^i\le L^{-P}(1+d)^P$.
The same proof on the $4k$ slot coordinates
uses the moment of the farthest slot
once, with factors $C_j L^{-3k/2-i}$
and $C_j L^{-3k/2-P}$. Insert the fine
projection on the full flat sum before
this last expansion. Its moments are
bounded at these orders. In the analytic
frame of Frame §2 the projected polynomial
moments of any total degree are linear
combinations of the tests through that
degree. This uses the analytic left
inverse on the range at zero, also on
the two possible raw lists.

After the outer derivatives, Taylor
expand the remaining old differential to
the integral remainder with $R$ arguments
in total. If there are already $R$, bound
it at the actual argument. The cost with
$R$ arguments is at most $C_j L^{-D-1}$.
For fewer arguments they are tested at
identity. Decompose a polynomial one-form
by Fixed marks (6). Its gradient is
an exact lattice difference on the
read patch, with site potential zero
at the root. Differentiating the gauge
identity once fewer times than the order
of the differential bounds this term by
$C'_j(1+b_{s+1})^{C'_j}t_{s+1}$, since
a positive derivative of the gauge
vector in normalized logarithms retains
one weak factor. For degree zero only
the gradient is present. The remaining
terms of degree $i$ have curvature
degree $i-1$ and cost $C_j L^{-1-i}$.

For zero slots the value was extracted
and the first differential vanishes by
color invariance. Thus one gauge remainder
costs $L^{-D+1-2}$. For one slot the
constant vanishes by color. One gauge
remainder costs $L^{-D+1-3/2}$,
one slot remainder with curvature costs
$L^{-3/2-P-2}$. The largest needed odd
weight is $D+1/2$. For at least two
slots the respective powers are bounded
by $L^{-D-2}$ and $L^{-D-1}$. All
remaining terms below $w$ vanish by
the stated readings. This proves the
first line of (2) including the scalar.

For the second subtract the compact
representative of $P_wG$ and apply the
first line at $w+1$ to the difference.
In the raw case take the raw representative
at that birth. For a test of weight
$w'\le w$, the potential degrees and the
total slot degree are at most $D-3$.
Thus all nonprincipal aliases vanish
through the orders tested. For the
principal alias a homogeneous potential
of degree $r+1$ yields the factor
$L^{-2-r}t_s/t_{s+1}$ in normalized
coordinates and a spin polynomial of
degree $l$ yields $L^{-3/2-l}$. Derivatives
of multipliers and changes of origin
give lower degrees which vanish by
Fields (5). Finally the reading at
the output weighs its $k$ slots by
$h_s^k$ and the input one by $h_{s+1}^k$.
This proves (2). In particular in type
maximum norms $\|H_w^{-1}\|\le 2^k$
on that type, since $t_s\ge t_{s+1}$.
Any fixed norm conversion on the space
of types belongs to $C_j$.

## 3. Vanishing profile readings and the columns

With the profile norm of §1 and the
corresponding test on the scalar before
extraction we claim
$$
 \mathcal P G=0\quad\Longrightarrow\quad
 \|T_s G\|_{A,s}+|u_s(G)|_{A,s}\le
     C_j L^{-\max(\bar w+1,w_0)}\|G\|_{2,s+1}.                    \tag{3}
$$
Use $\bar w$ of the specified parity
eligible at the output, or $\bar w<w_0$
with no readings. In addition to (1),
$$
 b_s a_s\le \rho_s,\qquad
 b_{s+1}a_{s+1}\le 2\rho_s/L,\qquad
 b_s a_s\le C M_{0,s}^{-19/20}.
$$
The last follows by bounding the ceiling
of $(\log(x+(11/(3\pi^2))\log M_{0,s}))^2$
by $C M_{0,s}^{1/20}$ with $x$ fixed.
The diameter in Tests §1 including all
descendants is at most $C(1+n)b_s a_s$.
This follows also by summing the mesh
spacings since all ratios are at least
three. There is no growth with the number
of earlier stages.

On the common short lift Taylor expand
the output test at the input root to
degree $\bar w-w_0$ if nonnegative. A
monomial of degree $i$ in input units
has coefficient bounded by
$(\rho_{s+1}/\rho_s)^i$. Its numerical
array has zero readings through $\bar w-i$,
so the contribution is at most
$C_j 4^i L^{-\bar w-1}$ times the input
cost by (2). For $m=\bar w-w_0+1$ the
remainder in input norm costs
$C_j(1+n)^m(4/L)^m$. For each derivative
of total order less than $m$ apply Taylor
to that derivative with its weight,
and for higher orders use the test norm
directly. The mixed derivative bound
uses only derivatives allowed by the
per-position rule. Apply (2) with $w_0$
to this remainder or to the whole test
if $\bar w<w_0$. Spare cover pays for
$(1+n)^m$ and the polynomial costs of
the numerical monomials. Use the direct
long and forced estimates off the common
lift. All zero readings used on a sum
refer to the same numerical polynomial
for each short input at that root. After
this cancellation the absolute majorants
of §2 apply with the test supremum inside
each entry. This gives (3) without any
loss in its exponent.

**Construction.** For each eligible weight
use the raw column of Fields Theorem 2
at the starting level, and require Fields
(13)–(14) at every step where the output
is eligible, with (1) of this note. In
particular write
$$
 B_s^o(f)= L^{-4}
     \sum_{\substack{u\ {\rm at}\ o\\\mathrm{children}}}
                   T_sD^{(w),u}_{s+1}(f)
    =\sum_{\substack{w'+|\gamma|\le w\\\mathrm{field\ and\ profile\ orders}}}
         D_s^{(w'),o}(\rho_s^{|\gamma|}\partial^\gamma f)
                                M_s^{(w;w',\gamma)} .              \tag{4}
$$
Use the requirements
$P_{w'}D_s^{(w)}(\ell^{[\alpha]})=0$
for $w'+|\alpha|\le w$ except for
$(w,0)$, where the reading is the identity.
We show that this determines unique
columns for the fixed raw choices.
They are the same independently of the
largest weight or number of other fields
in the word. Uniformly in the period and
starting depth,
$$
 \begin{split}
  \|D_s^{(w)}\|&\le K(J_s),\\
  \|L^w M_s^{(w;w,0)}-H_w\|&\le L^{-9/10},\\
  L^w\|M_s^{(w;w',\gamma)}\|
          &\le L^{-9/10}\quad ((w',\gamma)\ne(w,0)).
 \end{split}                                                       \tag{5}
$$
Here $K(i)$ is chosen before the ratios.
The raw bound refers to the stencil cost.
Use the output reserves of §2, including
exponent two.

Induct first in weight, then from the
starting end down to the first eligible
level. The initial readings hold by
Fields (5). The operations commute with
translating a root by one site at its
resolution, all its finer descendants
by the corresponding multiples, and the
tests with their lifted signs. The parent
tree contains all offsets. At a seam the
orientation of an odd column carries the
same sign as its odd reading. Thus the
numerical matrices are common to all
roots by Inverse §1. No claim is needed
that a fixed individual child and another
offset give the same matrix.

Read (4) in order of increasing
$w'+|\alpha|$ using the test
$\ell^{[\alpha]}$. A term with order
$(w'',\gamma)$ has zero reading unless
$\gamma\le\alpha$. Otherwise its left
multiplier on the matrix is
$P_{w'}D_s^{(w'')}(\ell^{[\alpha-\gamma]})$.
This is the identity for the same pair
and zero for other pairs of total order
at least $w'+|\alpha|$. All columns
needed for the strict lower terms are
known. This triangular solution uses
only the prescribed readings of the
undetermined column. It remains to
invert its diagonal matrix and verify
the readings of the resulting column.

The output monomial about the parent
is a sum of input monomials about each
child with factors at most
$C_j(4/L)^{|\gamma|}$, since the child
offset is at most $C a_s$ in physical
units. For $\gamma\ne0$ the input
column applied to that monomial has zero
readings through $w-|\gamma|$. Use the
second line of (2) at $w-|\gamma|+1$
for its readings at weights
$w'\le w-|\alpha|\le w-|\gamma|$.
Including its factor it costs at most
$C_j K(j)L^{-w-2}$. For $\gamma=0$
use (2) at $w$. The main term occurs
only for $(w,0)$ and is $L^{-w}H_w$.
The error in each reading is at most
$C_j K(j)L^{-w-1}$. The number of
solutions in the triangular list and
all reading costs on earlier columns
are bounded by pre-ratio constants once
the two bounds $K(j),K(J_s)$ are fixed.
So the matrix errors after multiplication
by $L^w$ are bounded by a pre-ratio
constant times $1/L$, giving (5).
In particular the inverse of the top
matrix has norm at most
$2 L^w\|H_w^{-1}\|$.

For its full norm split the input
constant into the compact representative
and the difference. On the difference
use (2) at $w+1$. Expand the profile at
the child as for (3) through $w-w_0$.
The positive degrees now gain
$L^{-w-1}$ in norm by the **first**
line of (2) and so does the remainder.
The average over children has norm
at most the maximum of these costs.
Consequently
$$
  L^w\|B_s^o\|\le C_j(1+K(j)/L).
$$
Subtract the lower terms of (4) and
multiply on the right by the inverse
of the top matrix. The lower terms are
legal because $j_{w'}+|\gamma|\le j_w$.
The triangular equations give all the
required readings after this inversion.
The resulting norm is at most
$$
    C_j^*\left(1+K(j)/L+
                         K(J_s)L^{-9/10}\right)
$$
with $C_j^*$ independent of the chosen
$K$'s. Choose $K(i)$ above the raw cost
and $4\max(C_i^*,C_{i+1}^*)$ at each
index. Now take each $L(j)$ sufficiently
large for (5), the inverse and the last
two terms in parentheses, for both
possible outputs. This closes the
induction, even for a cutoff at the
first level of an index. Equation (4)
does not use a higher column when
constructing a lower one.

## 4. Diagonal lifts, ordered inverses and differences

Take any fixed list $I$, with at most
$J_s$ members where a lift is used and
eligible top $\bar w$. Use the maximum
norm on the direct sum $\mathcal V_I$ of
§1. For all such $s$ the diagonal lift
of Fields (16) has bounded norm with
a pre-ratio constant at $J_s$. Indeed
each profile restriction to the diagonal
after $\alpha$ derivatives is tested
through $j_w$ more derivatives, with
$j_w+|\alpha|\le\bar w-w_0+1$. The
chain rule is the sum over choices of
position for each derivative. Use the
ordered test norm of §1. The reading of
a lift on $(w,\gamma)$ at $(w',\alpha)$
uses the monomial with index
$\pi(\alpha-\gamma)$, where $\pi$ adds
the indices of all positions on each
axis. It vanishes unless $\gamma\le\alpha$,
and by (4)–(5) it is zero for unequal
pairs with $w'+|\alpha|\le w+|\gamma|$.
For equal pairs it is one. Consequently
$\mathcal P\mathcal D_s$ and its inverse
are bounded by pre-ratio constants too,
by finite triangular inversion.

With the average on the left of (4)
acting on $\mathcal D_{s+1}$, its image
is $\mathcal D_s\mathcal M_s$ and
$$
 (\mathcal M_s v)_{w',\alpha}
   =\sum_{\substack{w,\ \gamma\le\alpha,\ w'+|\alpha-\gamma|\le w\\
                      \mathrm{field\ and\ profile\ orders}}}
    \left(\frac{\rho_{s+1}}{\rho_s}\right)^{|\gamma|}
    \frac{\pi(\alpha-\gamma)!}{(\alpha-\gamma)!}
       M_s^{(w;w',\pi(\alpha-\gamma))}v_{w,\gamma}.                \tag{6}
$$
Factor out from each **column** $(w,\gamma)$
the number
$L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$.
The remaining matrix differs from the
block diagonal $H_w$ by at most
$C_j L^{-9/10}$, by (5). Its inverse
has norm at most $2\max_w\|H_w^{-1}\|$
for large enough $L$. The inverse column
factors act on the **left** of this
inverse and are at most $L^{\bar w}$,
by (1). Use
$$
 \mathcal L_{s,i}=
 M_{i,s}^{-4}\mathcal M_{s-1}^{-1}
                     \cdots\mathcal M_i^{-1},\qquad i\le s.        \tag{7}
$$
The symbol $M_{i,s}$ here denotes
$a_i/a_s$ as in Spin history, not a
block of (4). Empty products are identities.

**Change of start.** On the same trajectory
at the same cutoff $N$ compare columns
started at $N$ and at $t<N$, using a
difference $\Delta$ in the order second
minus first. At the latter level use the
measured raw columns of Fixed marks §2,
including the actual gauge and fermion
substitutions. Only the marked data
change. Put
$$
     \omega_s=M_{s,t-1}^{-1/20}\qquad(s<t).
$$
The following estimates hold for both
starts, for each fixed $\epsilon>0$
and fixed eligible list and orders on
the whole interval:
$$
 \begin{aligned}
  \|\mathcal L_{s,i}\| &\le
           C_{\epsilon,I} M_{i,s}^{\bar w-4+\epsilon},\\
  \|\Delta\mathcal L_{s,i}\| &\le
           C_{\epsilon,I} M_{i,s}^{\bar w-4+\epsilon}\omega_s
                               &&(i\le s<t).
 \end{aligned}                                                     \tag{8}
$$
The first line holds also up to the start
itself. When there is no eligible reading
space all the coefficient operations
on it are omitted.

To verify this, for $s=t-1$ bound the
two columns and their matrices separately
by (5), with $\omega_s=1$. At $s<t-1$
work on the union of supports with
formal zero entries, aligning the
indicators before subtracting and
including the original arguments of
both systems in their own recorded
cells. Child centers are actual finer
sites by the odd refinements. These are
the support identifications of Birth
§3 and Comparison of starts §1. All
input readings of $\Delta D^{(w)}_{s+1}$
through $w$ vanish, including its top
constant reading. Thus (3) gives
$$
          L^w\|\Delta B_s\|\le
                      C_j L^{-1}\|\Delta D_{s+1}^{(w)}\|.
$$
Readings on the left have the same
estimate with an additional pre-ratio
constant by spare cover. Subtract the
triangular equations in (4) in their
order of solution. A multiplier difference
from an earlier column has a matrix
of (5) off the top block, and all
other differences are those of earlier
matrices with bounded multipliers.
Finally subtract (4) for the new column
and multiply by the second inverse of
the top block. This gives
$$
 \begin{split}
  \|\Delta D_s^{(w)}\|
       +L^w\max_{w',\gamma}
                  \|\Delta M_s^{(w;w',\gamma)}\|
   \le C_j\left(
      L^{-1}\|\Delta D_{s+1}^{(w)}\|+
      L^{-9/10}\max_{w''<w}\|\Delta D_s^{(w'')}\|\right).          \tag{9}
 \end{split}
$$
An empty maximum is zero. All constants
here depend at most on the pre-ratio
lists, including the $K$'s already
chosen. Choose positive bounds $A_i$
at each index covering the separate
start estimates at both possible
incoming indices. The left side of
(9) is bounded by $A_{J_s}\omega_s$
by induction in weight and down the
levels. Indeed it suffices to require
$$
 C_j\big(L^{-19/20} A_j+
          L^{-9/10} A_{J_s}\big)\le A_{J_s},
$$
since $\omega_{s+1}=L^{1/20}\omega_s$.
There is no condition on growth of
$A_j$ as a function of $j$. In particular
the differences of $\mathcal D_s$ and
$(\mathcal P\mathcal D_s)^{-1}$ are
bounded by $C_{J_s}\omega_s$, using
(5), the chain rule and the inverse
difference identity.

The column-scaled difference in (6)
is at most $C_j\omega_s$. Multiply it
by the two scaled inverses in order,
with a minus sign. After restoring
the inverse column factors we obtain
$$
 \begin{split}
     \|L^{-4}\mathcal M_s^{-1}\|
          &\le L^{\bar w-4+1/(100j)},\\
     \|L^{-4}\Delta(\mathcal M_s^{-1})\|
          &\le L^{\bar w-4+1/(100j)}\omega_s .
 \end{split}                                                       \tag{10}
$$
For this take $L(j)^{1/(100j)}$ above
the two pre-ratio constants for all
eligible orders and lengths of lists
through $j$. This choice is simultaneous
with §3 and (9). In a product the added
exponent is eventually at most $\epsilon$.
The finite earlier levels contribute one
constant bounded by the product of
$\max(1,L_{l}^{1/(100J_l)-\epsilon})$
over these levels, independently of the
two endpoints. In the difference of
products telescope once, keeping the
order in (7). The additional sum is
bounded by
$$
 \sum_{\substack{i\le l<s\\\mathrm{changed\ steps}}}\omega_l
  \le \omega_s\sum_{\substack{r\ge1\\\mathrm{level\ distances}}}
                          3^{-r/20}.
$$
This proves (8). Endpoint constants
such as $K(J_s)$ cost at most
$C_{\epsilon}M_{0,s}^{\epsilon}$ by
Integration (3) for every fixed
$\epsilon>0$. This last estimate is
only for a fixed number of endpoint
factors. Neither it nor a separate
constant per step is iterated in (8).

These results are on the common
unmarked integration. They do not
identify two renormalized fields by
equality of their underlying measure.
The normalization of products and
the limits require further estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
