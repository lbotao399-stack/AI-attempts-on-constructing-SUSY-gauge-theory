# The six remainders against the opposite current at total weight four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Contact (1)–(8)](overlap_regulator_contact_dec27.md)
  **0ffe727ea77ee197c1e3dd19444332640ebde5b7**.
* [Parts (1)–(5), §2](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Breaking (1)–(18)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Rows §1](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Ward (1)–(6)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Supercurrent (7)–(11)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Connected §1](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Charge §§1–4](overlap_schedule_charge_equivariance_dec27.md)
  **774f7d196de902755b396a1c8f978bb5ead849b0**.
* [Window (3)–(4), §2](overlap_current_comparison_window_dec26.md)
  **30e69f27b1122fcdf20d753172373db4d7d575d8**.
* [Phase (1)–(4)](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Spin (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Ends (5)–(8)](overlap_occupied_ends_dec24.md)
  **3c27ff60b3809220492baf75556549295d15ff1b**.
* [Fields (3)–(5), (11)–(16)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Equations (7)–(11)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Selection (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.

## 1. The bare coefficient

Use the increasing schedule of Coefficients (1),
the coupling and energy selections of Selection,
and the order of limits there. Let $a=a_N$ be
the microscopic spacing, $d$ the selected period,
$h_N,t_N$ the slot and link units, $\beta_N$
the fitted inverse coupling at the top and
$g_0^2=4/(\beta_N-2\kappa)$, with $\kappa$
the collar slope of Rows (4). Write
$y=x_N$, $S_N=\exp((\log\log y)^2)$ and
$t_N=S_N/\sqrt y$ with the reference $x_N$
of Coefficients. On its interval (1),
$\beta_N$ lies between $y/4$ and $2y$.

Take the reflected version of Parts (2), with
minus output and charge $+1$ modulo four.
Write $\bar\Delta_N^i$ for its six remainders.
Use exactly the rooted realization of
Parts §2. For $w^i-e_N^i w(\mathcal E_2)
=(v;x_1,x_2,0)$ in that channel,
subtract $x_1 O_1+x_2 O_2$ at the
row root and the two currents with
coefficients $v$ on $a\partial^c f$
at their own roots, where $\partial^c$
is the physical central difference.
This represents the indicated divergence
with coefficient $(x_1,x_2)-v$ after
summation. No difference is moved through
the boundary of a group of children.
Pair one with the plus output
$\gamma(F)\cdot X_+$ of Contact (2), where
$F$ is the original clover, $X_+=P_+ X$
is the plus part of the centered gluino,
$P_+$ the chirality projection and
$\gamma(F)=\gamma^{\mu\nu}F_{\mu\nu}/2$ with
$\gamma^{\mu\nu}=[\gamma^\mu,\gamma^\nu]/2$
in the Euclidean metric. Use the two labels
$$
          \bar\Delta_N^i(f),\qquad
                a^{-1}[\gamma(F)X_+](g).                           \tag{1}
$$
Thus **each** carries $1/(h_Nt_N)$. The two
smooth spin profiles $f,g$ are independent.
Use the full centered operation, the step
in the actual fitted law and field order.
Take the parent of the first label in
Connected §1 on joining these two labels,
and its parents thereafter. Equivalently,
one can average this rule and the rule using
the second label with fixed equal shares,
as in Columns §1. Use this decision on
the two incident labels alone. The single
labels are unchanged.

Run Products (4) on (1) with
$w_I=9/2+7/2-4=4$. Let $v_N$ be the vector
of its added local term at $N$, in the bare
stencil basis of Columns, using $a$ for
profile derivatives in this display. Thus a
coefficient on $\partial_\nu g$ is written
on $a\partial_\nu g$, and likewise for $f$.
Use the two-slot stencil divisor $h_N^2$.
Then, uniformly at the indicated periods
and cutoffs,
$$
             \boxed{\quad
            \frac{t_N^2}{g_0^2}|v_N|\longrightarrow0 .
                    \quad}                                         \tag{2}
$$
The result holds individually, with the
charges exchanged too. The change from
operator to field order has modulus one.
There is no numerical coefficient at any
step in this pair. We will only use this
particular incident operation to estimate
a raw product.

Indeed Charge, Lemmas 1–4, applies to the
raw remainders, including the negative
copies in Parts §2. The proof uses the
character of each starting term and the
full kernel of the low readings. The pair
has charge two, so a number and all products
of two curvatures are excluded. It has the
rotation law of a vector, since the two
output spinors have opposite chirality.
The weight-three charged bilinears are
scalars. Thus no undifferentiated bilinear
on $fg$ occurs. The remaining readings
use two letters, with one affine slot
or one affine profile and all other tests
constant. We shall estimate all of these
readings before taking any quotient by
summation by parts.

## 2. Reduction to a finite number of steps

Use the constants of Contact (4), namely
$$
        K=\lceil(1+\log\log y)^5\rceil,\qquad
        P=\exp(C(1+\log\log y)^3).
$$
A fixed power of $P$ absorbs all individual
scale polynomials in Products (7), all
single-step costs in our finite calculation,
$b_s^2$ with $b_s=\lceil(\log x_s)^2\rceil$,
and the top weights and ratios apart from
explicit powers of $y$. Use Step (3)–(4)
as in Contact. The last $K$ steps are inside
the plateau of Coefficients (1). For fixed
$A,B>0$ one has
$$
        P^A 2^{-K/4} S_N^B\longrightarrow0,\qquad
        P^{A(K+1)}y^{-1/2} S_N^B\longrightarrow0.                  \tag{3}
$$
For the first inequality the negative
exponent has degree five in $1+\log\log y$,
and for the second $\log y$ dominates
degree eight.

Put $M_{s,N}=a_s/a_N$ and $\eta=1/100$.
Use first the norm with profile length
$\rho_s=b_s^2a_s$ of Columns (1). For
the two singletons of (1) at level $s$,
respectively, Parts §2 and Columns (4)–(5)
give
$$
       CP^A M_{s,N}^{-3/2+\eta},\qquad
       CP^A M_{s,N}^{1/2+\eta}.
$$
In the first use Breaking (10), with the
central difference correction of Parts §2.
In the second the leading factor including
the children is $L^{4-7/2}$ times the
ratio of the adjacent slot and link units
at step ratio $L$. These ratios telescope.
Breaking (1) pays products of pre-ratio
constants, with a fixed cost at the
finitely many early indices.

In Products (4) write $Q_s$ for the
zero-reading pair and $z_s$ for the
regenerated vector. The nonlinear input
is bounded by $CP^A M_{s+1,N}^{-1+2\eta}$.
The linear step on the remainder, including
the projection and sum of the children,
costs $C_j L^{-1}$ at index $j$, by
Columns (3). With the fixed reference
$r_I$ this gives
$$
 \begin{split}
       |Q_s|+|z_s|&\le CP^A M_{s,N}^{-1/2},\\
  \left|\sum_{\substack{r_I\le s<N-K\\\mathrm{steps}}}
                  \mathcal L_{N,s}z_s\right|
                        &\le CP^A 2^{-K/4}.                        \tag{4}
 \end{split}
$$
For the first line allow $P$ to pay the
missing ratio at the forcing step. After
extracting $M_{s,N}^{-1/2}$ the remaining
linear exponents are at most $-1/2+\eta$
on each late step. In the second line
use the inverse with the volume factor
of Columns (7)–(8), bounded by
$C M_{s,N}^{\eta}$. A change back to
units $a$ on the first derivatives costs
$b_N^2$, also covered by $P$.

For the unsubtracted connected pair
write $c_s$ for its readings expressed
in the columns at $s$. By (4) of Products
and linearity,
$$
 c_N=0,\qquad
 c_s=L^4\mathcal M_s c_{s+1}+z_s,\qquad
 v_N=-\mathcal L_{N,N-K} c_{N-K}
            -\sum_{\substack{r_I\le s<N-K\\\mathrm{steps}}}
                   \mathcal L_{N,s}z_s .                          \tag{5}
$$
These are equations in $\rho_s$ units,
with $\mathcal M_s$ of Columns (6).
Indeed the unsubtracted pair minus its
column has the same recursion as $Q_s$.
The ordered inverse cancels one factor on
its right at a time. It is enough to prove
$|c_{N-K}|\le P^{A(K+1)}y^{-1/2}$ since
$\|\mathcal L_{N,N-K}\|\le P^{A(K+1)}$
and $t_N^2/g_0^2\le C S_N^2$.


## 3. The connected reading with two curls

Apply Window §2 and Contact §3 to the
last $K$ steps. We give the details needed
for the change of the second input from
two letters to one curvature and one letter.

Use the unscaled fine link logarithm for
the following description of the free
calculation. On the first input retain
the linear link coefficient of each
stencil multiplying a single letter,
with the flat spin kernel and all the
actual displacements of the differences.
On the second input retain the linearized
clover with its letter. Keep the two
divisors of (1). In the first input one
may discard terms with an explicit $g_0^2$
and the terms with $e_N^i,v,x_1,x_2$
of Parts. Indeed at the first step the cost
of an explicit coupling contribution is at most
$P^A g_0^2/t_N$ by the two-ended and trace
block sums of Breaking, Lemma 1. A cut
of those sums is made on whole blocks,
with the necessary chain moments. The
collar force has the extra linear factor
$2\kappa/(\beta_N-2\kappa)$ and its
nonlinear remainder has the cost of
Rows (4) on the regular test. At a failed
test use the undivided derivative and
the flag payment of Parts §2. The other
coefficients cost $C S_N^{1/4}/\beta_N$
times the complete stencil bound, by
Coefficients (2). This includes the
central derivative on a shifted profile.
All of these errors cost at most
$P^A y^{-1/2}$. The link Taylor remainders
on both inputs cost at most $P^A t_N$
even after restoring the divisor. In
particular each nonlinear term contains
a second link argument before division.
On a differentiated term a normalized
variation can replace that argument.

In every later step use Window (3) with
the actual adjacent $\beta_{s+1}$ in
the Gaussian term. At a given parent
the moments of a linear curl in weak units,
including its fixed-output noise, cost at
most $P^A$, since
$1/(t_{s+1}\sqrt{\beta_{s+1}})$ is bounded.
For the second moment keep the marginal
of the **whole** precision, with all
crossing rows. Window §2, items 4–6, gives
cost $P^A t_{s+1}$ on its covariance
error and on the difference of each mean
from the lifted linear germ. The product
of the two means is subtracted in the
connected term. The full mean and curl
law on the common lists are independent
of the tree tags by Phase §2. In the
covariance of means over tags the remaining
differences meet on the actual read lists.
The cost per relative placement and the
number of intersecting short lists at a
fixed anchor are bounded by $P^A$. The
same estimates apply to changes of a
spin end. Use the raw centered contraction
at entry and the projected one thereafter,
as in Phase (1)–(2). Each additional
unmarked occurrence gains $P^A y^{-1/2}$
in this interval by Window §2, item 3.
Hard arguments are fixed. Use the signed
changes of indicators on the common
rectangle, the length cuts and the
Gaussian tail bounds of items 1–3.
Their cost per step is less than $y^{-1}$
with the reserves there.

The flat expression for the output with
two spin slots and zero link arguments
can only come from the contraction of
the two gauge arguments. A contraction
of the spin slots leaves no open letter.
In this case the two letters have the
same chirality, so even this contraction
vanishes. At fixed links one open letter
is transferred by a linear end. A product
of two open images with no joining
contraction is removed by the logarithm.
After a gauge contraction the two open
letters still use their individual ends.
These statements follow also by expanding
the coefficient of the two odd sources
in the logarithm before moving them back
to field order. There is no factor two
from the mixed covariance.

For the estimates on a prescribed root
use a common smaller exponential rate as
in Window §2, item 1. Before joining, each
lifted vertex has its own rooted norm.
At the join, first sum the positions
of the first vertex at that root, then
the connecting covariance, then the other
vertex with its incident position fixed.
The last sum costs at most a factor for
the children and moments of the incoming
length, as in Marks §3. In detail the
anchor of the second vertex can vary
within the distance from the incident
position to that anchor. A shell of
radius $l$ has at most $C(1+l)^4$
positions. The spare exponential in
Phase (4) pays that moment. Keeping
the two original profile positions uses
the same distance bound. A first moment
on one position is paid by the same
reserve, also for an affine test with
the center at the final parent. Between
successive resolutions a first moment
in common microscopic units costs at
most an additional ratio and a bounded
cell shift in units of that ratio. Their
product through the interval is bounded
by $P^{A(K+1)}$. One may instead use
Columns (1) on each actual array and
evaluate the affine tests on the last
short chart.

Thus both model singleton operations
and the one joining operation have
cost at most $P^A$ per step in their
respective norms. The same bound on a
propagated error uses the actual Columns
(2) and Products (7), including on
the exceptional terms. Telescope with
one error at a time from the fine end.
There are at most $(K+1)^2$ choices of
a first error and a joining step for
each of the two incoming lines or the
joined line. Consequently the error
on all readings of $c_{N-K}$ is at most
$$
                   P^{A(K+1)}y^{-1/2}.                             \tag{6}
$$
Here and below $A$ can increase finitely
often. This estimate includes extension
of the short tests to the whole cover
and conversion by the inverse reading
of the columns. The lifted seam signs
are the prescribed ones on each
retained path. No assertion of a zero
spin mode on the finite torus is needed.

## 4. Cancellation on affine tests

In the calculation of §3 use $o,z$ for
the two original roots and write $e,e'$
for positive fine links. Work componentwise,
expanding the two open spin tests and
all finite contractions in their given order.
At constant spin and profile on the two
vertices let $A(o,e),B(z,e')$ be their
linear coefficients of the fine potential.
Suppress their scalar factors. For each
component these coefficients are translation
kernels on the cover. They satisfy
$$
      \sum_{\substack{o\\\mathrm{sites}}}A(o,e)=0,\qquad
      \sum_{\substack{z\\\mathrm{sites}}}B(z,e')=0 .              \tag{7}
$$
For $B$ each oriented plaquette circulation
has opposite coefficients on its parallel
edges, also in the average of the four
loops. For the product term the spin
difference kills a constant. For Bianchi
one sums a difference. For the force,
the clover divergence is a difference
and the linear Wilson force is a sum
of plaquette differences with opposite
incidences, also on adding the two link
placements of Ward (2). For the kinetic
term the spin kernel is $2D(0)-K(0)=0$
at momentum zero, with $D$ the half-overlap
and $K$ here the central Dirac difference
of Ward. The collar and overlap terms
already lie in (6). These arguments
hold before antisymmetrization in the
two open letters. They also prove (7)
with a constant spinor produced by a
derivative of a projection.

For the chosen term in the covariance
let $H(e,e')$ denote the fine potential
covariance from one step, lifted back
through all finer linear means. A
root-fixed slice can be used for both
arguments. Indeed both stencils kill
gradients on every spin test. By Window
§2, item 6, use periodic choices on
the cover at each step. The kernel $H$
is invariant under simultaneous translation
by the final block lattice. It need not
be invariant under a single fine shift.
It has absolutely summable rows and columns
with first moments at this finite depth,
by the gapped fixed-output covariance
and the intervening linear lifts.
The sum over the possible joining steps
is finite. An open spin test constant at
the final parent lifts to a constant at
every site. An affine one lifts to an
affine one, including possible constant
parts. Indeed all nonprincipal aliases
have a zero of order at least two in
Spin (7). Differentiating the principal
phase gives the fine position times
the constant multiplier and differentiating
the matrix gives a constant. The same
applies at entry with its projection.
Thus one affine test, whether a profile
or an open slot, changes just one
vertex in a term. For instance the
second becomes
$$
 B_1(z,e')=z_\mu B(z,e')+B_0(z,e')                                \tag{8}
$$
for one coordinate $\mu$, up to constants
and linear combinations. The second
summand is translation invariant in its
two arguments. It includes the displacement
of a slot from its root and the constant
from the band. For a changed first vertex
the same formula holds, with the displacement
moments of the half-overlap paid by the
exponential blocks.

Let $\mathcal C$ be the fine sites above
one final parent, a fundamental cell for
translations by $M_{N-K,N}$ in every
direction. Assign first the root $o$.
For an affine test on the first vertex,
the sum over **all** $z$ vanishes by
(7), at each $e'$. This includes the
constant test. For an affine test on
the second vertex, sum (8) over $z$.
One can subtract the coordinate of the
initial site of $e'$ from $z_\mu$ by
(7). The resulting function of $e'$
is translation invariant. Thus its image
$u(e)$ under $H$ is periodic with the
final cell. The remaining sum is exactly
$$
 \begin{aligned}
  \sum_{\substack{o\in\mathcal C,\ e\\
             \mathrm{sites\ and\ all\ links}}} A(o,e)u(e)
     &=
  \sum_{\substack{e\ \mathrm{based\ in}\ \mathcal C\\
                   \mathrm{links}}}u(e)
        \sum_{\substack{o\\\mathrm{all\ sites}}}A(o,e)
       =0 .                                                       \tag{9}
 \end{aligned}
$$
The regrouping translates the two
arguments of $A$ together and uses only
cell periodicity of $u$. It is justified
by the absolute first moments just
proved. If the second vertex is the
anchor, interchange the two vertices
and transpose the covariance in this
calculation. Thus the equal-share rule
has the same cancellation. In particular
an affine term has not been translated
past a cell boundary as a constant.

Equations (7)–(9) kill every flat reading.
Equations (3)–(6) prove (2) with the
original weight, original links and full
source product.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
