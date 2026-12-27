# Stationary graph, scalar and interval estimates through changes of order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Definition 3.1, §§7.1, 7.3, Theorems 8.1 and 9.1,
Lemma 9.3, §16.1, §48 and the endpoint calculation of
§122.2. Keep the exact physical and auxiliary choices of
Spin history §1. All admissibility and regularity hypotheses
of the indicated inputs are retained.

* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Fixed kernels §§3–5](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Stationary §§1–5](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Tree §4](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [Screening §§1–5](overlap_occupied_screening_dec24.md)
  **31a8c82d9ff8e6e20d903d7e37b856edc8a633ee**.
* [Gauge running §1](overlap_occupied_running_dec24.md)
  **52565373e8e22a80c3396679b6485691534042a8**.
* [Trajectory §§1–2](overlap_occupied_trajectory_dec24.md)
  **861e6c03a5bd8857304e336f339076d1115f7b58**.
* [Normalization §§2–4](overlap_order_normalization_dec26.md)
  **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.

## 1. Requirements on the stages

Write $j$ for a smoothing index, $s$ for a
scale level and $J_s$ for the index at that
level. A plateau is the interval of levels of
one index. Use consecutive indices starting
at $J_0\ge6$ and constant $L_s=L(J_s)$ on each
plateau for $s\ge1$. Take the ratios nondecreasing.
The step on two adjacent levels uses the
incoming index. Each finite cutoff truncates
this one schedule. In particular the final
plateau in a truncated history may have just
one level. With the incoming and outgoing
orders use the monotone requirements of
November §16.1. The positive stiffness and
the normalized fundamental metric in
Stationary §1 are fixed throughout.

First choose the data at each index required
before the block ratios, including those at
either neighboring transition. Then choose
the ratios as sufficiently large powers of
three for these requirements and the strict
contractions below. One can impose that the
exponents are multiples of any one fixed
positive integer. At this point all the
fixed-ratio constants can be used in choosing
the delays and minimum lengths of plateaus.
The reference inverse couplings and lengths
of the comparison bands are
$$
 x_s=x+\frac{11}{3\pi^2}\log M_{0,s},\qquad
 b_s=\lceil(\log x_s)^2\rceil,\qquad
 S_s=\exp((\log\log x_s)^2).
$$
The reference $x$ will be taken sufficiently
large. Stationary quantities are computed before
any wave or kinetic correction from the
interacting integral. Write $n_s$ for the side
in sites. Besides the physical tori allow a
history ending at a level $i\ge0$, with only
$s\ge i$ used, on any of the shorter tori
satisfying the side conditions below. This
shortening does not change the finer schedule.

**Theorem.** There are finite choices as above
such that the following statements hold.

1. At each level with index $j$ the two
   stationary graph rows and the stationary
   scalar of Stationary (1) have bounded
   exponential norms at positive rates. The
   bounds and rates may depend on $j$ and the
   fixed ratios at neighboring indices, and are
   independent of finer depth, finer ratios
   farther along the schedule, and period. The
   two periodic Taylor matches have the stated
   winding errors for antiperiodic spin on all
   axes. In particular the displaced kernel
   hypotheses of Spin history §4 can be met.
2. Write $u_{g,s},u_{f,s}$ for the unit gauge
   and matter increments of the step from $s+1$
   to $s$. The former uses the infinite-period
   prescription. The latter uses the periodic
   stationary germ. With $c_s$ the centers of
   Trajectory §2, for every interval $i\le t\le N$
   where the history is defined,
   $$
      \left|c_t-c_i-\frac3{\pi^2}\log M_{i,t}\right|
       \le C\big(1+(\log x_t)^{1/100}\big),\qquad
      c_{s+1}=c_s-u_{g,s}-u_{f,s}.                                  \tag{1}
   $$
   At a fixed $t$ the bound involves only the
   two endpoint stages and a summable mesh error.
   With $c_0=x$, $3x_s/4\le c_s\le3x_s/2$
   on every complete history.
3. On two tori sharing the schedule and bare
   spacing, write $n_s$ for the smaller side.
   The matter increments differ by at most
   $\exp(-n_s^{3/4})$, after delay. The same
   estimate, in correspondingly decreased
   exponential norms, holds for the common-lift
   comparison of the stationary rows at $s$.

The estimates on sides apply for $n_s\ge B_j b_s$
with finite $B_j$ at each index chosen after the
block ratios. For (1) and the third assertion
we can admit every box with $n_i\ge b_i^2$
at sufficiently large delay. No order-uniform
stationary analytic strip is asserted.

## 2. Recovering the rate as well as the bound

For the gauge history use November §§8–9 and
§16.1 with their two possible transitions.
The uniform widths of the quadratic and
classical data there are chosen before the
ratios. For the gauge loop radius one can
also use a bound depending on the index
and the two neighboring ratios. Indeed by
(9.4) and Screening §5 its recurrence is
$$
     \|r_{2,s}\|\le C_j L^4+C_j L^{-2}\|r_{2,s+1}\|,
     \qquad L=L_{s+1},\quad j=J_{s+1}.
$$
The norms here are the prescribed path norms
for the relevant sides of that transition.
Require the second coefficient below $1/4$.
On a constant stretch a radius
$4\max(1,C_j L(j)^4)$ has slack. A step
entering the next lower index from such a
radius produces a finite bound there, and
iteration of the recurrence returns it to
the radius of the lower index in finitely
many further steps. The startup radius is
zero. The plateau argument below makes
this observation simultaneous for every
cutoff. This bound can be put below the
allowance of §16.1 by delay. The loop does
not enter the classical Hessian.

For matter use exactly the periodic prescription
of Stationary (1), including the subtraction
in its §4, with the projections of Spin history.
The covariance under root-fixing tree changes
in Stationary §2 uses only covariance at the
two ends of this step. At identity the flat
transferred graph is zero by Spin history (2).
All signed permutations, reality and the
invariant color bilinear therefore apply at
a transition. This gives the same normalization
$u_{f,s}=2m$ of Stationary (5), with $m$
the ordinary scalar moment there.

Use the ordered list of rows consisting of
the graph at curvature orders one and two,
then the scalar at order two. For each use
the anchored absolute norm of Stationary §3
with weight $(1+d)e^{a d}$, $d$ the indicated
total radius. Fix the pre-ratio constants for
a step of index $j$ using Theorem 8.1 and
Spin history (7). In the same-order inherited
part the respective factors are
$$
     C_j L^{-1},\qquad C_j L^{-3},\qquad C_j L^{-1/2}.               \tag{2}
$$
In the first two this follows from
$L^{5/2}L^{-3/2}L^{-2k}$ for $k=1,2$.
In the third subtract the two curl rows at
the anchor in the ordinary sum. Through
distance $\sqrt L$ use the first fine
difference on either factor for a cost
$C_j d/L^5$ before counting $L^4$ anchors.
Past it use the extra moment for the gain
$1/\sqrt L$ after counting anchors. Include
the bounded ordinary-moment projection.
As in Stationary §3 choose a pre-ratio
upper bound for the **output** rate to
absorb the displacements of the flat ends
and curls. The old length in the new weight
is at most $3d/L$ apart from those displacements
and a fixed constant. Thus (2) holds also
from rate $a$ to rate $a'$ provided
$$
              6a'\le L a.                                         \tag{3}
$$
The length difference for a winding input is
at least $a L n_s-3a'n_s\ge aLn_s/2$ in
the exponential. This absorbs the polynomial
circulation costs there by increasing the
side threshold once the positive rates are
fixed. The constants in (2) do not depend
on a lower bound for $a$. Take all three
coefficients below $1/4$ and $L\ge24$.

The remainder in the estimate of a row uses
only earlier rows of the list at the two levels
and the prescribed classical data. More
precisely, omit the incoming row in that order
and subtract the full projected lower terms
at the output. For the scalar use both completed
graph rows and omit the incoming scalar. A
positive input rate for every lower row gives
a finite bound at some positive output rate.
Indeed the first stationary derivative is the
tree lift. Its second derivative is the
inverse slice Hessian applied to the cubic
force, with the gap and exponential conjugation
of Stationary (4). The differentiated rectangular
formula uses products with the two Gram
inverses at identity. These have a positive
rate by Spin history §4 at zero displacement.
Differentiated input and transport factors
cost fixed powers of length. The rooted sum
of each such product converges after a finite
decrease of rate. The gradient zeros of the
first unmatched order convert the link tests
to the based circulation tests at the cost of
the axial path powers of Stationary §3. The
same proof for the rooted trace gives the
scalar. These arguments use the gap at
the particular ratio, and the resulting
rates need not satisfy (3) for the next
change of index if chosen independently.

Here is the order of choices that resolves
this last point. For steps with both indices
$j$ choose successively, in list order, a
positive rate $a_k(j)$ and a radius $B_k(j)$
for row $k$. Take the rate below its pre-ratio
upper bound and below half the available
generated rate given the earlier choices,
decreasing also for the lifts and the extra
moments in §3. Take the radius at least four
times the resulting generated bound and at
least one. The resulting bounds propagate on
that plateau by (2). This first choice uses
no radius at the next higher stage.

For an incoming list at $j+1$ within its
chosen bounds apply one transition to $j$.
By taking the output rates sufficiently small
in list order, (3) and the generated estimates
give some finite radii at positive rates.
There is a finite integer $r(j)$ such that
after $r(j)$ further steps with both indices
$j$ the original list bounds at $j$ hold.
To see this, begin with the first row. At each
step use the smaller of twice the current
rate and $a_1(j)$, starting below $a_1(j)$.
This obeys (3), and in $r$ steps the radius
is bounded by
$$
             4^{-r}B_{\rm in}+\tfrac13 B_1(j) ,
$$
where $B_{\rm in}$ is the radius just after
the transition. Both tests reach their
required bounds after finitely many steps.
During these finitely many steps keep the
later rows at any admissible positive rates
in list order and the resulting finite radii.
Once the first row stays inside its bounds
at both ends, the generated estimate for the
second is its original one. Repeat the doubling
and radius argument on that row and then on
the scalar. Include the gauge loop recovery
above. This gives $r(j)$ independent of the
location of the transition.

Take every full plateau at index $j$ to have
at least $r(j)+2$ levels. Starting with zero
graph, scalar and loop at a cutoff anywhere
on its plateau gives the original bounds on
the entire truncated plateau. Proceed downwards.
Every subsequent transition now has its input
in the original bounds. At each index use
the maximum radius and minimum positive rate
over its finite recovery segment and its
original bounds as estimates for the whole
plateau. For applications of (2) the actual
rates in the argument can still be used.
In particular this procedure never requires
selecting $L(j)$ above a threshold depending
on an already chosen $L(j+1)$.

For the compatible curved arguments use the
last paragraphs of Fixed kernels §4. For
each of the finitely many bounds at adjoining
steps, cut the stationary displacement tail
in the weaker norm so it costs less than
half the cap of Spin history §4. Take the
minimum side to exclude retained windings.
Every remaining term contains at least one
curvature, with a fixed bound on its path
length. Taking the repaired plaquette cap
small gives the other half. Apply the two
clipping inequalities there and take the
good-domain delay after these choices.
This uses the first two Taylor orders only.
For higher link derivatives differentiate
the resulting paths at their actual arguments
with the same fixed extra powers and a rate
decrease. No iteration of higher derivatives
of the stationary germ is needed.

## 3. Winding and two physical periods

Use Stationary §5 with the character
$(-1)^{\sum_\mu w_\mu}$, the sign for a
path of winding vector $(w_\mu)$ on the
four axes. On an open path first strip
the sign of a shortest representative.
A discrepancy costs at least half the
side in path length. On a closed path
it costs a whole side. Thus each of
the two Taylor identities at the current
level has error bounded by
$C_j' e^{-c_j' n_s}$ with positive
$c_j'$. Here and below a primed constant
can use fixed ratios, neighboring choices
and all recovery bounds for this index.
The reciprocal of a positive rate is also
a finite constant of this type. Step
constants may use both endpoint indices.
The same prescription of the periodic
rows is used on both spin meshes.

For two physical boxes compare the
periodic germs by Tree §4. At one step
all connected paths shorter than a fixed
small fraction of $n_s$ have a common lift.
The remaining terms have an exponential
tail including every fixed path derivative
under consideration. In an inverse use
the resolvent identity on the short-lift
product, reducing the rate for the error.
The slice Hessian is treated on a periodic
repeat of a single tree, returning to the
rooted endpoint frames. The gauge rows
are those on the common cover by Theorems
8.1 and 9.1, with the finite determinant
error of Lemma 9.3 included separately.
The scalar moment is a bounded linear
functional in these norms.

To make the estimate on inherited errors
precise, use a fixed smaller fraction of
the rates chosen in §2 on the first row,
a still smaller fraction on the second,
and then on the scalar. At the same order
(3) is preserved. For a change of a lower
row in a generated term, telescope its
finite product, differentiating inverses
by the resolvent identity. A connected
length bounds all its endpoint distances
up to fixed multiples and the original
polynomial powers. Thus one can take the
successive fractions small enough to pay
all these powers. Equivalently choose
these fractions during the rate construction
of §2 in increasing order of the rows,
including the recovery of the decreased
rates by the same doubling procedure.
There are only three rows. In particular
when a rate recovers, the smaller rate
needed on a later row can be kept small
until the lower rate has recovered. This
may increase $r(j)$ by a finite amount.
In the resulting weaker norms the sum
$D_s$ of the row discrepancies, including
the step increment discrepancy, satisfies
$$
           D_s\le C_j'\big(e^{-c_j'n_s}+D_{s+1}\big),\qquad D_N=0 .
                                                                    \tag{4}
$$
The value at $N$ uses the identical zero
input, with no increment at $N$.

Choose the delays to give
$C_j',1/c_j'\le(\log x_s)^{1/100}$
at both ends of every step, increasing
them for fixed extra constants as needed.
With $n_s\ge b_s$, $n_{s+1}\ge3 n_s$,
$$
 C_j'e^{-c_j'n_s}\le\tfrac12 e^{-n_s^{3/4}},
 \qquad C_j'e^{-n_{s+1}^{3/4}}\le\tfrac12 e^{-n_s^{3/4}}.
$$
These follow from $c_j'n_s\ge n_s^{199/200}$
and $\log C_j'\le(\log n_s)/200$ at large
enough delay. Induction in (4) proves the
third assertion. It also covers uniform
comparison with the infinite cover by using
short lifts there.

## 4. Telescoping before estimating

Write $\Pi_s^f$ for the two-phase Hessian of
Screening §1 on the physical spin mesh and
$J_s^f=\Pi_s^f(q e_0)/(n_s^4 q^2)$, $q=2\pi/n_s$.
The extra superscript here distinguishes this
number from the smoothing index. The linear
symbol at zero in Spin history (6) is fixed
even at a transition. With the graph and two
derivatives bounded as in §§2–3, Fixed kernels
§5 gives
$$
 \begin{split}
 \left|J_s^f-\frac{2}{3\pi^2}\log n_s\right|&\le C'_j,\\
 |J_s^f+u_{f,s}-J_{s+1}^f|&\le C'_j(1+\log n_s)/n_s .                \tag{5}
 \end{split}
$$
Indeed one uses the diagonal half-step spin
wave at each level. Every gauge shift of the
spin mesh has the same lower distance from
zero on that level. The even transverse
subtraction has the integrable errors bounded
on a dyadic shell of radius $r\ge3q$ by
$C'_j(r+r^2+q/r)$. The leading angular mean
is $16/24-16/8+8/4=2/3$, with adjoint trace
eight and one Gram factor $1/2$ as there.
For the second line the stationary identity
compares **these same** two projections at
the adjacent endpoints, by Spin history (2).
The principal amplitude is $L^{-1}$ with
error at most $C'_j q$ and the nonprincipal
ones cost $C'_j q^{J_{s+1}}$ by Theorem 8.1.
The alias error, the ordinary moment reading
and the winding discrepancy therefore have
the same bound as in Fixed kernels (8), with
the new stage constants. The factor
$1+\log L$ can be included in $C'_j$.
There is no repeated use of the first line
of (5) inside an interval.

For gauge use $P_s(d),H_s(d)$ of Gauge
running (1), at a positive cut $d$ in
momentum component three. The classical
germs and their paths have the bounds
of Theorems 8.1 and 9.1 at this index.
At one endpoint the massless annulus
error after the two derivatives is at
most $C'_j r^{-3}$ by (9.44), taking
the auxiliary mass to zero first at
$r>0$. The slab loss on each shell
$r\ge d$ is at most $C'_j d/r$.
With $C_A=8$ in the specified metric
the transverse coefficient is
$$
 \frac{2\pi^2}{(2\pi)^4}4C_A
             (1/4-4/24-1)=-\frac{11}{3\pi^2}.
$$
Thus $|H_s(d)|\le C'_j$ uniformly for
$0<d\le1$. For one step use (122.7) in
the form of Gauge running §1,
$$
 u_{g,s}+\frac{11}{3\pi^2}\log L
        =\lim_{d\downarrow0}\big(H_{s+1}(d)-H_s(Ld)\big),
                          \qquad L=L_{s+1}.                        \tag{6}
$$
The two restricted determinant eliminations
there use translation by this coarse cell,
the slice gap at this ratio, stationary
matching through order four and the unit
metric at zero. These hold for the two
actual adjacent indices by Theorems 8.1
and 9.1. The tree change uses the gradient
of §8.7, and the pulled cut uses $Lp_3$
in the fine zone. On the simultaneous gauge
tangent the Ward test cancels the term of
order two from changing the background.
The principal power is $L^4 L^{-2} L^{-2}=1$,
and higher aliases vanish through order two
in the mixed response. The fixed-output
determinant is gapped. Its contribution
after the auxiliary period limit equals
the prescribed increment since both loop
remainders have zero quadratic reading.
No neighboring ratio enters this elimination.
The endpoint at $s$ must use the classical
data already produced at $s$, including
on the first step of a plateau.

At fixed $i,t,N$ take $d$ at $t$, and
$M_{s,t}d$ at $i\le s<t$. After summing
(6) only the two endpoints remain, even
if the interval contains many changes
of $J$. Then take $d$ to zero. Likewise
sum the second line of (5). After the
delays of §3 the error sum is bounded by
$$
 \sum_{\substack{i\le s<t\\\mathrm{levels}}}
   C'_{J_{s+1}}(1+\log n_s)/n_s
 \le\sum_{\substack{i\le s<t\\\mathrm{levels}}} n_s^{-1/2}
 \le\frac{n_i^{-1/2}}{1-3^{-1/2}} .
$$
Apply the first line of (5) at $i,t$ only.
Subtracting the screening contribution
$2/(3\pi^2)$ from $11/(3\pi^2)$ gives
(1). Finally $9/11-3/4=3/44$ and
$x+(9/11)(x_s-x)\le x_s$ for $x_s\ge x$.
The error in (1) is at most $3x_s/44$
after increasing $x$. This proves the
center bounds.

## 5. Simultaneity

The pre-ratio conditions involve only the
finite neighboring data of §§1–2. At fixed
ratios first perform the finite recovery
calculations, including the rate requirements
for (4), and the cap choices. Increase the
side constants for the winding and chart
requirements, and increase the entrance
thresholds to dominate all finite constants
in §§3–4 by the indicated logarithmic power.
This includes requiring $B_j\le b_s$ at
the first level to which it applies. The
same inequalities for a new step can be
imposed already at its coarser end. Require
$b_{s+1}\le2 b_s$ and, for the assertion
on shortened boxes, $b_{s+1}^2\le3 b_s^2$
by increasing the thresholds once more.
All these conditions hold for all sufficiently
large entering $x_s$ since the ratios are
fixed at that point.

Increase $x$ for the initial index. Extend
each plateau to meet its recovery length
and the next entrance threshold before
raising the index. Each step increases
$x_s$ by at least $11\log 3/(3\pi^2)$.
All plateaus can therefore be finite and
can be extended further to meet any other
finite requirements of this type. The
test $n_i\ge b_i^2$ propagates by
$n_{s+1}=L_{s+1}n_s$. The arguments
on the truncated history apply at every
cutoff, including the first level after
a change of order. This proves the
theorem. It controls stationary terms,
without asserting reentry of the full
integrated corrections.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
