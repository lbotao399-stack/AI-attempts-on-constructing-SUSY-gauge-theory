# One integrated step on the five stationary readings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **8650434429aefe368c251089f4e588d76568c45c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Regular (1)–(4)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Stretch (1)–(3)](overlap_channel_jets_dec27.md)
  **f532d69f290cbbb67c71d1d9fc28090c45821dc8**.
* [Breaking (3)–(5)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Columns §§1–2](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Step §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Integration §§1–5](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Kernels §§2–4](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integrated §§2–6](overlap_regulator_step_dec27.md)
  **5cdfc0906422c190f402475b07b9f321b0151269**.
* [Jets §§2–4](overlap_regulator_jets_dec27.md)
  **2e87e557dde4e78770cd8285c1c4b6620f25e8f2**.
* [Match §§1–3](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Mixed §§1–3](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Generated §§2–3](overlap_occupied_generated_dec24.md)
  **a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb**.
* [Components §§2–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Rectangular (5)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Spin Gaussian §§2–4](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.


## 1. A single linear map

Work on Stretch (1), so $t<N$ is the top
level of the interval, $j$ the common index,
$h$ the slot weight and $L=L(j)$ the ratio.
The weak radius $t_s$, inverse coupling
reference $x_s$, length $b_s$ and factor
$S_s$ are those of Regular §1. Denote the
regular comparisons of Stretch §3 by $H_s$,
including the divisor $1/(ht_t)$, prescribed
by a vector $c$ of the five readings at $t$.
Their level readings are $(t_s/t_t)c$.
At a prescribed parent $o$ use the actual
linear transfer $T_s$ of Breaking (4) with
all its unmarked fits fixed.

**Proposition.** In the array norm of Columns
§2 at $P=j-2$, $R=j+1$, with profile norm
Breaking (3) and the reserved covers, one
can use common placements such that at every
internal step
$$
 \boxed{\quad
 \left\|L^{1/2}
       \sum_{\substack{u\ \mathrm{over}\ o\\\mathrm{children}}}
         T_s H_{s+1}^u-H_s^o\right\|
        \le \frac{S_s^{1/8}}{x_s}|c| .
       \quad}                                                      \tag{1}
$$
This includes the value norm of the assigned
exceptions. The placements are simultaneous
for every subinterval, every $c$ and the
physical column construction on this schedule.

Here are the placement details. At every
index and before the delays reserve the common
lift of Columns §2 and Marks §4 at the prescribed
parent. Use a ball of radius $C_j b_s$ with
all its guards, taking the same finite choices
for every occurrence of a distinguished single
label. It contains the projected short input
of diameter at most
$$
       C_j(1+(2b_{s+1}+1)\lceil L^{1/3}\rceil/L)
$$
and the cut attached lists in those estimates.
Include also connected products with at most
two further short elementary vertices of the
retained calculation in §3. For these the
radius of the union is bounded by the sum of
the three inspected diameters along overlaps.
Choose the cuts on true lengths as small
fixed multiples of $b_s$ after fixing the
ratio. Use the bounded-radius guards in
Marks and Match §1. The previous common ball
contributes at most twice its radius multiple
divided by $L$, so the enlargement closes,
and the number of cover balls remains bounded
before the ratio is chosen. Impose the same
short-cutoff margin at either adjacent
transition, as in Columns. This placement
concerns only marked terms. The unmarked
expansion is unchanged.

More precisely apply the rule to the short
retained lists term by term, independently
of coefficient values, before summing at
the parent. For a change from test $\chi_{X'}$
to the common test $\chi_B$, put
$(\chi_{X'}-\chi_B)F$ on the specified flags
with its old test, in addition to $\chi_B F$.
This is the exact identity of Marks §4.
Use the common transports and seam signs.
Keep long terms on their actual supports,
and put in both signs of a tail when completing
a short kernel. For all other terms use
Columns §§1–2. In particular one need not
move a general regular interaction to the
common ball. The same rules apply to the
single-label coefficients when forming
products. All radii, short tests, signed
averages and tie shares are chosen before
deciding on the input vector or the end of
an interval. The rule is linear on the
array of labelled coefficients. Subtraction
of $H_s$ is coefficient subtraction on the
common chart, using the identical labelled
positions on the next integration. The
operation adds and subtracts a specified
regular array in that space. No invariance
of later readings under a different expansion
of the same integrated observable is required.

## 2. Bounds on a regular interaction or a wave

It suffices to take $|c|=1$. Put $y=x_{s+1}$,
$g=y^{-1/2}$ and let $p_s$ be a scale polynomial
as in Regular §1. Use $C'_j$ also for constants
including the $L^4$ children and $L^{1/2}$.
We first bound the sum involving at least
one of the residual inputs $E_{s+1},K_{s+1}$
or the difference from zero wave. We claim
the following upper bound **after** restoring
the divisor,
$$
   C'_j(1+b_{s+1})^{C'_j}
             \big(\|E_{s+1}\|+|z_s|\big)+p_s g^3 .                \tag{2}
$$
No expansion of the regular input in weak
fields is used.

In the rooted connected expansions of Marks
§3, mark one such occurrence. For the wave
use the analytic kernel disk of Kernels §3
at fixed ratio with the flat scalar removed,
so a first difference costs $C'_j|z_s|$ on
the fixed-link kernels. The derivative of the
unmarked comparison exponent also counts as
one vertex. Higher powers can be bounded on
the smaller disk by Cauchy's estimate. Step
(7) uses this same change. The scalar
independent of the mark drops out of the
increment. Every term with a seed, a held
hard argument, a changed successful test or
an exceptional input has the corresponding
forced estimate of Integration §§2–4, with
the packing and profile restoration of Marks.
The activation price is spent once on the
actual sites or actual tail coordinates.
A fixed number of lost weak powers, any
fixed step polynomial and the finite marked
placement costs are paid by Regular (2).
These terms cost at most $p_sg^3$ in (2).
For an interior profile split use the failure
bound of Generated §2. The assertions about
a changed test refer to its signed discrepancy,
where a supplying failure must occur.

For regular terms containing an additional
small vertex use the geometric sum of Marks
(1) at both connected expansions and the
exclusion restoration. After fixing the mark
and the chosen occurrence, every further
unmarked interaction costs at most $p_s g$.
The geometric majorant with one differentiated
vertex is bounded by a fixed multiple of the
one without it when the ratio is below $1/2$.
At this stage even a scale polynomial on the
mark and on the chosen occurrence is harmless.
Indeed Regular (1) gives
$\|E_{s+1}\|+|z_s|\le p_sg^2$, and Stretch
(3) gives the bounded mark. These terms are
also in the last summand of (2).

For the remaining contributions it suffices
to bound the one additional occurrence with
the mark, including the product subtracted
in a covariance, or the variation of the
mark alone. The possible losses at this
order require a bound **without** powers of
$S_s$. We give it explicitly.

* Discard covers $n>(1+b_{s+1})^2$ of the
  chosen regular input with their spare
  $e^{-c n}$ in Integration (8) and Marks §3.
  The cost $p_s e^{-c(1+b_{s+1})^2}$ is
  below $g^3$ by Regular (2). In the remaining
  terms retain the actual marginal on the
  union of the two read lists. Only overlapping
  lists have to be counted, including overlaps
  from contractions, windows and tags. For
  kernel attachments first sum rooted at the
  touching position, with the exponential loss
  on length as in Integration (5)–(7). A
  remaining unbounded attached length can
  similarly be cut at $(1+b_{s+1})^2$.
  Thus the lists and all choices of incident
  sites have size polynomial in $1+b_{s+1}$.
  An anchor change costs the power $P(R+1)$
  of one plus their joined diameter. The
  regular input may have arbitrary spin
  degree. Retain the two gains
  $\sqrt{b_L}/h$ for a contraction and the
  open factor $C_j L^{-3/2}$ per remaining
  slot as in Integration §4, where $b_L$ is
  the fixed contraction bound there. The
  unused geometric gain pays the placement
  polynomial in the degree and the choices
  of the at most $R$ differentiated positions,
  also if a wave derivative acts on an end.
* At fixed tags and **without** a held hard
  argument the slice variable is
  $a=\bar a_{\rm cut}(B)+gZ$ at coarse
  potential $B$. Use the centered marginal
  with covariance $y C_{\rm cut}/\beta_{s+1}$
  of Integrated §4. At fixed $Z$ the normalized
  sensitivity in a whole input direction at
  first order costs $C_j t_s/t_{s+1}$, plus
  $C'_j t_{s+1}$ times a polynomial in the
  lists and $|Z|$, by Integration §5. Higher
  sensitivities have that latter bound. Each
  normalized derivative of the marginal acts
  on its covariance, with the same weak gain
  and a trace or quadratic polynomial as in
  Integration (4). The $S_{s+1}$ velocity of
  a **held** argument in that formula is absent.
  Smooth interior profile derivatives either
  have the compensated width of Integration
  §3 or use the discarded Gaussian tail. Use
  the chain rule through $R$ on the input,
  without a further derivative on its scalar.
  The ordinary moments of every fixed power
  of $|Z|$ are bounded by a polynomial in the
  list size.
* For the one-slot part of the mark before
  division a curvature factor, or one of its
  positive variations, costs at most
  $C'_j(1+b_{s+1})^{C'_j}
      (t_s+t_{s+1}+g(1+|Z|)^{C'_j})$
  on the same lists. This follows from the
  chart paths and the zero flat value in
  Stretch §3. The ratios to $t_t$ are bounded
  by (1) of Stretch, since $g/t_{s+1}=1/S_{s+1}$.
  For the three-slot part use the bounded
  $x_t^{-1}/t_t$. The unscaled derivatives
  of the slot kernels and the wave variation
  are bounded by the fixed-ratio kernels on
  the regular chart. After normalization
  all these costs have only fixed powers
  of $1+b_{s+1}$ and Gaussian polynomials.

The same estimates hold for a product of
means on the two lists with the required
tag overlaps. Combining the three bounds
proves (2). In particular the argument also
applies when the one chosen regular input
is the residual scalar on a large cover.
The improved estimate Regular (1) is what
allows the product bound here.

## 3. The retained terms at zero wave

Take out the common divisor and first use
the one-open list $G$ of Stretch with the
residual interactions absent. This is the
conditional calculation of Integrated §§2–3
with the following changes. Work at index
$j$ with the true greater derivative orders,
allow a fixed window polynomial on the
inverse-coupling coefficient, and keep the
nonzero leading readings. We detail these
changes to establish the error
$$
             p_s g^4+
        C'_j(1+b_{s+1})^{C'_j}g^2 t_s                              \tag{3}
$$
before division by $ht_t$.

Count every link or Gaussian displacement
with degree one and every explicit classical
$\beta_{s+1}$ with degree $-2$. The mark
starts in degree one by its zero flat value.
Through total degree three the other small
vertices number zero, one or two. A classical
interaction needs at most its cubic and
quartic terms, an unscaled one its first two.
Use the rescaled logarithm of Components
and Match §2 as in Integrated §2. Each
additional unmarked degree has the factor
$g$ with a scale polynomial. To see the
remainder for the mark itself, on the cut
lists each external argument or displacement
costs $p_sg$ including its positive variations.
With $k<4$ differentiated arguments of a
smooth row expand through $3-k$ further
arguments with integral remainder. With
$k\ge4$ keep it at the actual argument.
Both give four weak factors on the omitted
term. When several output derivatives hit
the same argument the argument is counted
only once. Finite derivatives of the
undivided comparison are bounded by
the differentiated paths and projection
kernels of Stretch and Kernels §§3–4.
For this calculation one may reserve the
finitely many additional smooth derivatives
of the **comparison** and elementary kernels
before delay. All derivatives of order up to
$R$ on actual regular input arrays have
already been handled in §2. At order one
the leading mark can be nonzero, so the
geometric remainder starts with three
extra unmarked degrees. This gives $p_sg^4$
as in Integrated §2. Cuts and the removal
of the interior profiles in this polynomial
calculation cost at most
$$
 g^{-C'_j}p_s\left(e^{-c'_j b_s}+
          e^{-c'_j S_s^2/(1+b_{s+1})^{C'_j}}\right)
$$
by Generated §§2–3 and §1 above. This fits
(3) by Regular (2).

At fixed tags use normalized connected moments,
with an odd marker to the left making the
marked vertex even. For the joint third
cumulant the disconnected coefficients are
$1-1=0$ and $1-3+2=0$. If $q$ classical
vertices and $k$ Gaussian pairs occur,
connectivity gives $r=q-k\le0$. At external
degree $n$ the retained terms have
$n-2r\le3$. For $r=0$ all other vertices
are classical and the pairings form a tree.
Writing $C$ for the ideal slice covariance
at unit inverse coupling, $R_{\rm int}$ for
the classical interaction with its minus
sign in the exponent, and $G$ here for the
fixed-link open image, one obtains
$$
 \left[
 G-(\partial_aG)C\,\partial_aR_{\rm int}
 +(\partial_aG)C\,(\partial_a^2R_{\rm int})C\,\partial_aR_{\rm int}
 \right]_{\le3}.                                                   \tag{4}
$$
The bracket retains degrees through three
in $B$ at the **affine** Gaussian center.
The two orders of the path with the mark
at an end cancel the divisor two. A mark
in the middle has two first derivatives
of $R_{\rm int}$ of degrees at least two
each. By Integrated (5), (4) is exactly
the stationary transfer through degree
three. This includes the third response
of the fine field and both orders on the
open end. In comparing the affine mean to
the ideal one its defining right side
vanishes at identity, so at most two
derivatives of the inverse are needed.
As in Integrated §3 the cut error follows
by telescoping the inverses and differentiated
paths on their connected lifts. The extra
output orders $R$ act on the Taylor terms
or the remainder just bounded. They require
no higher polynomial test of the aliases.

At $r=-1,n=0$ a one-slot term is zero
by color. The three-slot term has one
Gaussian connection to the linear occupied
difference. It is exactly (2) of Stretch,
with positive sign and no factor two.
At $r=-1,n=1$ use the connected rooted
coefficient bound of Integrated §3. To
spell out the dependence on $j$, the
joined kernels include the window inverse,
the affine mean, classical and occupied
derivatives through the indicated degrees,
and a bounded number of Taylor terms on
the mark. Their fixed-length estimates use
the positive rates of Stationary history
and Stretch. One can also bound every
remaining finite placement on the common
lists by a fixed power of $1+b_{s+1}$.
At least one coarse argument or direction
is present. Hence the term costs the second
summand of (3). A higher coarse remainder
at any raw power $r$ uses the cutoff
$3+2r$ before disconnected subtractions,
as in Integrated §3. Even $r=2$ needs
only degree seven, from two cubics and the
first term of the mark. The extra degree
in each remainder brings its cost to
$p_s g^4$ including the factor $y^r$.

For the three-open input use the actual
$Q$ with norm at most $C'_j/x_t$. All flat
ends are kept in Stretch. A single pairing
leaves a zero flat color covector. The
term with all ends open at flat links is
independent of the integration variables,
so its connected moment with another
vertex vanishes. Restore its field
dependence and that of the transported
output representative. Their first link
terms, and the one-slot response of the
pairing, are bounded by the second summand
of (3) by the same rooted estimate. Their
higher remainders cost $p_sg^4$. This is
the interior, three-excitation case of
Integrated §5. There is no raw pairing
to add on the interval (1) of Stretch.

Finally the coefficients of conditional
degree one and two at the marked root
are tag independent up to $p_s e^{-c'_j b_s}$.
They are the stationary linear and quadratic
terms, the zero flat color term and the two
flat three-open contributions. Use the
root-fixing slice change of Stationary
history on the first two and the induced
linear covariance change on the joined
pair of Stretch (2). For the actual ratio
of tag averages through degree three the
extra terms are connected products of
these lower conditional coefficients with
one or two unmarked coefficients. Include
zero covariances and sum over the full
marked list on the common ball before
subtracting the tag-independent coefficient,
as in Integrated §3. Disjoint tag lists
are independent and the remaining overlap
counts cost only fixed powers of
$1+b_{s+1}$. Thus the differences cost
$p_s e^{-c'_j b_s}$. Average the conditional
third coefficient itself with its uniform
bound. This proves (3). None of the
conditional cancellations used a vanishing
first-order **reading** of $G$.

## 4. Putting the costs together

Subtract the representative $H_s$ on the
common chart. Its unmatched orders have
the same remainder as in (3), with the
exponentially small finite-chart corrections
of Stretch §3. After division the first
term of (3) is bounded by $p_sg^3$ since
$t_t\ge g/\sqrt2$. The second uses
$t_s/t_t\le\sqrt2$. Adding (2) and using
Regular (1) leaves
$$
       C'_j(1+b_{s+1})^{C'_j}\,
          (1+S_{s+1}^{1/32})\,g^2+p_sg^3 .
$$
By Regular (2) the fixed polynomial including
constants can be put below $S_s^{1/32}$,
and $S_{s+1}/S_s\le2$. Delay once more to
absorb the fixed factors and the extra $g$.
This proves (1), including the short failures
and all retained lifts. The comparison is
on one step, with the same $H_{s+1}$ as
used in the preceding subtraction. It does
not yet estimate a product of matrices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
