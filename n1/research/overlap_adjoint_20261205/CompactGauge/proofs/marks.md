# Local insertions on one interacting copy

## Readings before the limit

Use the real integration of [the fit](fit.md) and [the step](step.md).
The reference here is a simply connected simple factor. Keep
one source of the same parity as each field, with square zero,
also for repeated tests. For $q$ odd factors moving all sources
to the left gives $(-1)^{q(q-1)/2}$ in their original order.
Use combined even monomials until reading the answer. In
particular the exponential divisor counts unordered selections
and the subword extraction includes its Koszul sign. All
stencils act on the **left** of the incoming ket.

For the weight $w$ reading $P_w$ at a site use only regular
entries with cover less than $\lceil L(J_s)^{1/3}\rceil$, with
the value of a slot-free short entry at identity taken out first.
In radial gauge at this site, a homogeneous connection of degree
$r+1$ is equivalently a closed homogeneous two-form $B$ of degree
$r$. Indeed the form is its exterior derivative and Cartan's
formula with the radial vector gives

$$
 \mathsf A_B(X)_\mu=X^\nu B_{\nu\mu}(X)/(r+2).
$$

These are coordinates on connection germs. The actual curvature
and its ordered covariant derivatives include all commutators.
Use all polarizations of the link exponentials of the unit-edge
integrals of $t_s\mathsf A_B$, one derivative per argument.
Use $h_s^k$ times the ordered coefficient on the $k$ free
projected polynomial spin tests of degrees $l_i$, in its actual
lists. Thus the range $V_w$ consists of the invariant forms
symmetric on the $n$ curvature arguments, alternating on the
$k$ spin arguments, of

$$
 w=\sum_{\substack{1\le i\le n\\\mathrm{curvature\ arguments}}}(2+r_i)
 +\sum_{\substack{1\le i\le k\\\mathrm{spin\ arguments}}}(3/2+l_i).
$$

The gauge fixing is by the parallel transport of each radial
segment starting at the origin. Its residual action is the
constant group. No equation of motion is imposed. There is
no invariant single color argument. The first positive even
and odd weights $w_0$ are $3,7/2$ by the metric pairings.
Retain weights through $J_s,J_s-1/2$, respectively.
The bounds in [the history](history.md) supply the flat
moments, including at the bare end. Each potential degree
and the **total** spin degree are at most $J_s-3$.

Use $h_s^{-k}t_s^{-n}$ times invariant contractions of the
projected skew clovers and the centered letters with symmetrized
centered covariant differences. In the faithful representation
the clover in plane $\mu,\nu$ is the orthogonal Lie projection of

$$
 \frac18\sum_{\substack{\epsilon,\epsilon'=\pm1\\\mathrm{orientations}}}
  \epsilon\epsilon'(U_{\epsilon\mu,\epsilon'\nu}
                   -U_{\epsilon\mu,\epsilon'\nu}^{-1})
$$

with the two displayed steps followed by their opposites
in the same order. Each difference is half the signed sum
of the two parallel shifts. In the full expansion the product
of signs has $w-3k/2$ distinct formal factors, even for equal
axes. The insertion of a potential of degree $r+1$ in an edge
integral has polynomial sign degree $r+2$, including the
directed edge. A spin test has degree at most $l$, with
the projection acting as the chiral identity at the highest
degree. Thus a reading of weight $w'<w$ vanishes by summing
a missing sign. At $w'=w$ every sign occurs once. Fewer
than $n$ link derivatives give zero. At $n$ each clover
is differentiated once and the resulting coordinate tests
are the ordinary derivatives of $B$ and the spin polynomials.
They span all dual coordinates. Project onto the symmetries
and average over the compact group. For $n'>n$ the blocks
carry $t_s^{n'-n}$. This finite triangular system gives
a uniformly bounded right inverse on the good domain.
In particular a non-Lie component of a matrix product was
never used as a color coordinate.

## Integer and discrete charge

On both slot rows taken together the use of the projected
tests in place of unprojected chiral tests on polynomials
through degree $r$ is the map

$$
 H=1+\sum_{\substack{1\le|\beta|\le r\\\mathrm{derivative\ indices}}}
     A_\beta\partial^\beta,\qquad
 H^{-1}=\sum_{\substack{0\le i\le r\\\mathrm{finite\ series}}}(1-H)^i.
$$

This follows by differentiating the analytic multipliers of
[the complementary rows](history.md) at zero. The matrices
can exchange chirality. Tensor and alternate, keeping total
degree as filtration. For each downward closed list of
field and profile readings the kernel is unchanged, and
a top reading on the kernel of the lower ones is unchanged.
These statements apply separately at each profile monomial.
They also hold upon removing the top constant reading.

Let $S_\alpha$ multiply the two chiral letters by
$e^{i\alpha},e^{-i\alpha}$ respectively. For a lift
$\mathsf G_v$ from the preceding paragraph replace it by

$$
 \frac1{2k+1}\sum_{\substack{0\le j\le 2k\\\mathrm{phase\ samples}}}
 S_{-2\pi j/(2k+1)}\mathsf G_{S_{2\pi j/(2k+1)}v}.
$$

Unprojected tests intertwine the circle exactly. Each term has
the same lower zeros and leading value by the kernel argument.
The finite sum selects the integer charge since the difference
has modulus at most $2k$. Also average over spin lifts of signed
permutations, diagrams and the compact Chevalley involution
acting on the full tensors. These normalize the circle, with
antilinear transformations on both sides where required.
For example in the octet the product of two positive chiral
bilinears and the product of one of each have four letters
and equal inversion sign. Their charges are $4$ and $0$,
distinct modulo six. Both coefficients are nonzero on two
distinct orthogonal colors. The sign alone cannot select them.

In the actual step use only the cyclic operator of
[the index law](index.md), with angle $2\pi/(2h^\vee)$ on the
reference. A contraction removes opposite letters, a rotation
preserves number, and the regional average gives precisely the
allowed number changes. This acts on the whole array even when
its empty component vanishes. An extracted number requires zero
total charge modulo $2h^\vee$. On twisted covers transport the
actual rank character as in [the frame](frame.md).
For the comparison with the physical metric, the coordinates of
a fixed geometric connection are multiplied by $\sqrt{2l}$.
Thus a physical curvature divided by $g_*=\sqrt{2l/x}$ has
factor $\sqrt x$ in the reading coordinates. At a reference
level $r$ the remaining conversion per volume for a type is
$a_r^{-w} t_r^n h_r^k$ as in
[the simple-color calculation §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/simple_columns.md).
It does not change the bare coefficient.

## Tests and the two starts

For a set of physical positions use $\rho_s=b_s^2 a_s$.
On the box hull of all descendants take the maximum over
total orders of the sum of the moduli of the ordered derivatives
at that order times $\rho_s$ to the order, with a limit per
position. Take a supremum over points. Use a short lifted chart
with the actual signs or the full torus. Take the dual unit
test supremum **inside** the absolute coefficient sums of
[the step](step.md). A one-field column uses $w-w_0+1$
derivatives. For products through order $D$ use $D+1$ per
position. A larger permissible derivative list decreases the
dual supremum. Two functionals on disjoint sets of positions
multiply with constant one. To prove this fix the remaining
positions, realize the sum over their derivatives by phases
and apply the other functional to this combination. For the
two fixed lengths, each concatenated ordered derivative
occurs once. Restricting to a diagonal gives the sum over
positions by the chain rule with the same bound. There is
no derivative of a presence test.

At a start $t<N$ use the actual composite centered row with
wave factors and the retained gauge sampler, with the full
good indicator on a stencil and its guard. At $N$ use the
original **unmasked** stencil, splitting it for estimates only.
Use the third list of [the frame](frame.md). Composing adjacent
substitutions on the incoming ket proves the retained formula
with the same incident contractions. A good clover or any of
its positive normalized derivatives costs $C_j t_t$, since a
positive derivative of a group product has this factor.
At the top a bad piece costs $C_j t_N^{-n}$ in value. Assign
one incident failure by a fixed order, retaining all predicates.
For a fixed list of length $p$ there are at most
$p(2C_j+1)^4$ incident occurrences per failed site for stencil
radius $C_j$. The extra log cost is at most
$C_{j,p}(1+\log x_N)$ per **distinct** site, absorbed by
the bare flag exponent. This applies also to disjoint groups
of such lists since a nonzero profile derivative requires
membership in the closed support, and a bare counterterm
reads all its arguments at one point. The unrestricted degree
case uses its own weighted sum below.

## Replacing the support exactly

Use [the January correction §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_anchor_flags_jan01.md)
also at a comparison between two starts. Here is the operation
for our supports. Every constituent retains all argument sites,
paths, old tests, absent competitors and guards. For a term
on $X$ with flag set $D$ augment to $X^+$ with all required
new roots, parent sites and any common comparison ball.
Use the old transport. The regular split is

$$
 1_{X\cap D=\varnothing}
 =1_{X^+\cap D=\varnothing}
 +1_{X\cap D=\varnothing}
       1_{(X^+\setminus X)\cap D\ne\varnothing}.
$$

Keep the first term in the exponent. Expand the second terms
and the old packing together, requiring only **old** disjointness
of old exceptional vertices. Join intersecting enlarged supports.
Each component carries the union $J$ of the old assigned flags.
It must be nonempty. For each second term require
$X\cap J=\varnothing$ and $(X^+\setminus X)\cap J\ne\varnothing$.
Keep all other old tests inside, requiring the exterior of $J$
in the enlarged union good. The output is a disjoint packing
of components with their internal data. Indeed in an old packing
every additional flag belongs to an old entry that intersects
the enlarged set. Hence the assigned union is exactly the
restricted flag set. Splitting the components recovers the old
packing and the indicated summands uniquely. The nonempty
test counts no witnesses. Two regular factors moved to the
same flagged site with a single exceptional factor $K$ give
$E_1 E_2 K$, even when several flags at other sites also
witness the failure. Dropping the second term would give zero.
This identity precedes pairing, division and the subtraction
of numbers. It applies to linear corrections and all mixed
coefficients simultaneously. Pure numbers have no support.

For a cover of $n$ balls of radius $b$ the site count is
at most $(2b+1)^4 n$. Adding an incident root within bounded
distance of a descendant and a common ball of radius $C_j b$
costs a bounded number of balls at placement. Attach the
old covers along an intersection tree. With $P=D-2$ and
$D+1$ derivatives, moving by $d'$ costs at most
$(1+d')^{P(D+2)}$ by the moment and direction inequalities.
Here $d'\le C_j(1+b)(1+n)$ on the joined cover. The number
of possible old roots costs at most $C_j(1+b)^4(1+n)^4$.
Use spare cover for the powers of $1+n$. For the single
missing term the sum over other unmarked packing hits $B$
is bounded by

$$
 (2b+1)^4 n B \exp((2b+1)^4 n B),\qquad
 B\le C'_j e^{-c'_j S_{x_s}^2}.
$$

In fact the other unmarked supports are disjoint and must
hit the marked support directly. An old marked exceptional
entry needs only the exponential. A component with several
marks and no old marked exception still needs at least one
old exception. With weighted hits including marked vertices
count the extra copy with its original majorant. The rooted
sum divided by its distinguished estimate is bounded by

$$
 \sum_{\substack{q\ge0\\\mathrm{tree\ edges}}}
       [4(2b+1)^4B]^q\le2
 \quad\text{for}\quad 4(2b+1)^4B\le1/2
$$

where $B$ now bounds the full weighted hit with spare cover.
Use $n^q e^{-n}\le q!$ for children at one vertex, as in
[the step](step.md). Charge the extra balls and movement
only at placement. The same argument applies inside either
connected expansion. It counts each seed on the union once.
For a flat comparison truncate displacements only in the
comparison array beyond $C_j b$ with loss $p_s e^{-c'_j b}$.
On the common good ball telescope the intervening plaquette
strips between axial choices. Each undifferentiated difference
or positive normalized derivative costs
$C'_j(1+b)^{C'_j}t_s$. Elsewhere keep the exceptional estimate.
All net scalar emissions are recalculated after placement.
This last point applies also to a single moved mark.

## Total derivatives

Here are the derivative relations used before any diagonal
restriction. Let $V$ be the direct sum of the positive $V_w$
and $R_0=\mathbb C[p_1,p_2,p_3,p_4]$ act by the four commuting
total derivatives. Filter by the minimum constituent count.
Commutators in a derivative raise the count. In the associated
graded the product derivative acts diagonally and every spin
coordinate module is free.

For clarity take the exterior complex of the four $p_\mu$,
with differential deleting each exterior factor with alternating
sign and applying the corresponding $p_\mu$. On $R_0$ the
complex is the tensor product of the four one-variable
complexes, each an isomorphism onto positive powers plus the
constants at degree zero. Hence positive homology vanishes.
On $R_0\otimes_{\mathbb C}H$ for any other module $H$ the
change from the first-factor action to the product action
is triangular in first-factor degree with identity top, by
applying each monomial to $1\otimes H$. This proves freeness.
On a single linear curvature the relations are the images
from exterior degree three by the linear Bianchi identity.
Exactness at degree two identifies the resulting module $B$
of coordinates with the first kernel in

$$
 0\longrightarrow B\longrightarrow R_0^4
 \xrightarrow{p\cdot} R_0\longrightarrow\mathbb C\longrightarrow0 .
$$

Tensor over $\mathbb C$ with $H$. The two free middle modules
show by the two connecting maps that positive homology in
degree $i$ on $B\otimes H$ equals that in degree $i+2$ on $H$.
Two curvatures shift past four. The single curvature has no
invariant vector. Project onto the required symmetries and
average over color. The projections commute with the differential,
so positive homology vanishes also on these direct summands.
At fixed weight with weight one per exterior factor the
filtration is finite. Kill the leading cycle by a boundary,
then repeat in the next filtration. This proves positive
acyclicity on $V$ itself.

Choose invariant complements $U_w$ to derivative images by
averaging a real Hermitian metric over the symmetries above.
The map $R_0\otimes U\to V$ is onto by weight induction.
Its kernel $K$ has $K/(p)K=0$ by degree-one exactness and
the choice in degree zero. A least nonzero weight is impossible.
Consequently with $z$ counting half-units, $H_U(z)=(1-z^2)^4H_V(z)$
for the dimension series. The spin pair counts at weights $3,4,5$
are $6,4\cdot16,4\cdot40+\binom{16}2$. The two-form counts
at $4,5$ are $21,6(24-4)$. The mixed pairs at $7/2,9/2$
give $24,4\cdot20+16\cdot6$. At $9/2,5$ add $20,6\cdot10$
from the alternating color tensor and $4,6\cdot6$ from
the [symmetric cubic](channels.md) when present. Thus

| Primitive dimension | $3$ | $7/2$ | $4$ | $9/2$ | $5$ |
|---|---:|---:|---:|---:|---:|
| $A_r$, $r\ge2$ | 6 | 24 | 61 | 104 | 192 |
| Other simple types | 6 | 24 | 61 | 100 | 156 |

In every sublist take $(\partial^\gamma u,f)$ by
$(u,(-1)^{|\gamma|}\partial^\gamma f)$ **before** identifying
positions, including in contact terms. This gives all
representations the same answer by freeness. The unit acts
by the ordinary integral. The single free curvature needs
its own construction.
