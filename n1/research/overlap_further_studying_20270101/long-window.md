# Comparing columns at a distance proportional to log log of the inverse mesh

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the selected four-AP theory of
[Thin frame](thin-frame.md), the same increasing schedule and
the quantitative normalization of [Current size](current-size.md).
This note concerns the size of the error of the Gaussian approximation.
All comparisons are on fixed finite lists. No expansion of a
charge in diagrams is used.

## 1. Statement

Use $M=a_j^{-1}$, $g=(\log M)^{-1/2}$ and write $\mathfrak p$
for a factor at most $g^{-o(1)}$. This upper-bound convention
allows different factors at different occurrences. We take levels
well inside the constant parts of the schedule, for example the
levels near the square of the initial $x$ there as in
[Short §1](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
Choose $K$ least with $L^K\ge g^{-100}$ and use
$[j-K,t]$, $t=j+2K$. Here $L$ is the ratio on this interval.
The entire interval is available by the cubic growth between
plateau ends. We have $x_s/x_j\to1$ there and
$x_j\asymp g^{-2}$ by [Charge scales (1)](charge-scales.md).
Any fixed powers of $L$, $K$, the scale polynomials, $P_j$
and the fixed-order comparison constants are $\mathfrak p$,
as are the reciprocals of the exponential rates. Even the
shorter-window constants $X_j^C$ of [Local flux](flux-collapse.md)
have this property. A product of $K$ scale polynomials need
not have it.

There are compatible moving coordinates of the same type as
in Thin frame, on the **same physical fields**, with these properties.

* The separated smooth profile comparison to the free theory
  and the merged coefficient comparison of [Two scales §2](two-scales.md)
  have errors bounded by $\mathfrak p g$. Here the merged
  comparison uses the full Taylor cut of any fixed order, with
  the same moment-subtracted output profile. On the full list
  the merged comparison uses ordinary polynomial coordinates,
  before imposing the field equations.
* The symmetry correction, the free cancellation and the normalized
  translations have errors bounded by $\mathfrak p g$ from their
  free values. For the charge before free cancellation use
  the phase of Physical brackets (4).
* In the resulting coordinates, with $s_j$ fixed by the
  $Z_v$ test of Two scales, on each fixed cut
  \[
       g/\mathfrak p\le |s_j|\le \mathfrak p g,\qquad
       \|T_j/s_j-\delta\|\le\mathfrak p g .                         \tag{1}
  \]
  In the lower bound one may take $\mathfrak p\ge1$.

The improvement uses the gap on **zero readings twice**, once
to compare an insertion at the prescribed normalization level
and once to bound the effect of errors made below that level.
Starting a bare interacting polynomial at $t$ and bounding its
mixings by $L^{C K}$ would be insufficient.

We use [Short §§3–6](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
with its [supplement](../overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md),
[Columns §§2–4](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) and
[Generation §§3–4](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
The corrected step inputs are [Physical step §§2–6](physical-step.md),
[Fixed period §2](fixed-period.md), Thin frame §§2–3 and
[Two scales §2](two-scales.md). Below we give the estimates
needed to change the length of the window. In particular we
do not use Thin frame (3) with this value of $K$.

## 2. Bounds for forms without a loss at each step

Use the axial variables, polynomial norms and covariantization
$\mathcal C$ in Short (16)–(18). Fix the total degree budget
of the list, adding budgets on every join. Take the exponential
rate $\kappa$ sufficiently small in (20). There are two useful
bounds for the *flat* one-child map. On open ends only, and
also with noise included, we have
\[
   \|P_s\|_{\kappa}\le\mathfrak p \|P_{s+1}\|_{\kappa/2},\qquad
   \|P\|_{\kappa/2}\le \|P\|_0^{1/2}\|P\|_\kappa^{1/2}.             \tag{2}
\]
Indeed Short (20) uses at most $\kappa/4$ of the exponent on
each input. Polynomial factors use at most a further $\kappa/4$.
The second inequality is Cauchy–Schwarz on the coefficient
sums. Both bounds hold also with the sum over roots. In a
multilinear term use (2) on every factor and a new constant
just once for that join, by the spanning tree bound of (21).
The open estimate needs no change for a polynomial with free
color indices transported to its root.

Here are details of the use of (2) over many steps. First
follow one uncontracted flat stencil of weight $w$ from $t$,
along the ancestors of **one site**, with no profile.
Normalize its open image $F_s$ by multiplying by $M_{s,t}^w$.
Use the linear pieces of the stencils with zero polynomial
moments below $w$, the mesh curl units and the regular projected
spin arguments of Short (7). One may use symmetric differences
with the specified leading symbol on each radial jet, taking
the linear combination dual to the free polynomial coordinates.
This is the flat stencil prescription before curvature corrections.
The ordinary polynomial moments of the normalized image vanish
below $w$ and its $w$ reading is the prescribed one. This follows
at each step from the principal polynomial action in Generation §4.
All nonprincipal aliases vanish to the fixed Taylor order.
Shifts of the root in taking a derivative multiply lower moments.
One does not need a lower bound on the norm of an open spin
projection.

Put $A_s=\|\mathcal C F_s\|$ in the actual single-root array
norm and $B_s=\|F_s\|_\kappa$. Then, with $e$ smaller than
every fixed power of $g$,
\[
 \begin{split}
    \|F_s\|_0&\le\mathfrak p(A_s+e B_s),\\
    A_s&\le \mathfrak p+C_J L^{-1} A_{s+1}
                                       +\mathfrak p g B_{s+1},\\
    B_s&\le\mathfrak p \sqrt{(A_{s+1}+e B_{s+1})B_{s+1}} .         \tag{3}
 \end{split}
\]
Here $J$ denotes the plateau index and $C_J/L<1/2$.
For the first line use the common-box recovery in the supplement
§3. When recovering the original linear-curl polynomial from
its nonlinear representative there can also be terms of size
$\mathfrak p g B_s$ from higher curvature pieces. They may
either be put on the first right side and propagated into
the third line, or removed by triangular inversion on the
fixed degrees. Indeed the retained substitution has diagonal
the identity in the axial variables, and its strict part raises
the link degree. The omitted lengths pay $\exp(-c'_J b_s)$,
which is smaller than every fixed power of $g$ over this
interval. There is no recovery of signed profile coefficients
from a norm on smooth tests in (3).

For the second line split off **exactly** the readings
through $w$ on $\mathcal C F_{s+1}$. These are the flat
values in the corresponding link and spin units up to
$\mathfrak p(g+e)B_{s+1}$, by the finite derivative bounds
of Thin frame §3. Use the compact right inverse there.
The normalized one-child estimate on the remainder is
$C_J/L$ by Columns (2) with $w+1$. Deleting the contractions
in comparing to the open step costs at most
$C_J L^{w-J-2}$ on the actual norm, absorbed into this same
coefficient, by Physical step §6. The difference of the
open step from the transported flat form costs
$\mathfrak p(g+e)B_{s+1}$ by the single-step comparison in
Thin frame §3. This last comparison only uses differentiated
fixed-order polynomials, so in the normalized inequality a
single factor $L^w$ is harmless. The third line follows from
(2), including that factor.

Taking maxima over any initial stretch from $t$ gives
$B\le\mathfrak p(1+A)+\mathfrak p\sqrt{g+e}\,B$ and
$A\le\mathfrak p+\mathfrak p gB$. The initial stencil costs
$\mathfrak p$. Hence both maxima are $\mathfrak p$, independently
of the stretch. Wick order **at the receiving scale** now costs
$\mathfrak p$ once by the polynomial covariance moments in
Generation §4 and (2) with a reduced rate. By Short Lemma 3 this
is the full flat transport of the initial Wick stencil modulo
a number. The number omitted in writing Wick stencils without
their constant term can be restored by the same covariance
moments. In the spin factors this assertion uses the regular
slots, with contraction $M_{\rm spin}-P$ in the notation of
Short §4. A raw contraction would leave a spurious lower field.

## 3. A singleton with data at the middle level

For one coordinate of underlying weight $w$ sum the flat
images in §2 with the weight $M_{j,t}^{w-4}$ of Short (7).
Use the complete test norm through $w$, with the profile
kept variable. At a given ancestor there are
$M_{s,t}^4$ sites. The test norm on their positions pays
for taking their values, and a fixed number of derivatives
in the profile units costs at most $\mathfrak p$.
Thus at $j\le s\le t$ the resulting flat Wick form $F'_s$
and its covariantization $U_s$, omitting numbers, satisfy
\[
  \|F'_s\|_\kappa+\|U_s\|\le\mathfrak p M_{j,s}^{w-4},\qquad
  U_s=\mathscr T_s U_{s+1}+E_s,\quad
  \|E_s\|\le\mathfrak p g M_{j,s}^{w-4}.                           \tag{4}
\]
Here and below decrease $\kappa$ a fixed number of times as
needed after §2. The map $\mathscr T_s$ is the actual linear
return including its child sum. In the estimate on $E_s$ one
uses all contractions, with (22) of Short on a single polynomial
input and the corrected estimates of Thin frame §3. The
placement of singletons at a given ancestor retains their
actual profile positions. Equivalently apply the one-child
estimate on each descendant with a variable numerical value
of the test at its original site and sum absolute bounds.
The factors $L^C$ in converting one step are $\mathfrak p$.
A separately prescribed mesh profile derivative is applied
afterwards as in Short (8).

Let $\mathcal D_s$ be the actual column lifts through $w$.
Use the actual full reading $\mathcal P$ on all the
components through $w$, including the profile indices.
Decompose $U_s=\mathcal D_s a_s+V_s$ with
$\mathcal P V_s=0$. By Fixed period (1), after projection
along the lifts and summing the children, the recurrence
for $V$ has multiplier at most $L^{3-w+1/100}$.
All constants in this multiplier are the pre-ratio ones
of Fixed period §2. Thus
\[
  \|V_s\|\le \mathfrak p M_{j,s}^{w-4}
                         (g+M_{s,t}^{-9/10}).
\]
In the coordinate recurrence
$a_s=L^4\mathcal M_s a_{s+1}+z_s$ the same bound holds for
$z_s$, by (4) and projection of the one step of $V_{s+1}$.
At $j$ choose the *actual* lift with coordinate $a_j$.
This defines our new columns by weight, and hence their
derivatives by the mesh rule. The lifted array $A_s$ obeys
\[
       \|A_s-U_s\|\le \mathfrak p M_{j,s}^{w-4}
                                      (g+M_{s,t}^{-4/5}).         \tag{5}
\]
Indeed iterate the inverse on the $z_i$ from $j$ through
$s-1$. The factor $M_{i,s}^{w-4+o(1)}$ is the product bound
in Fixed period §2, since the constants left after taking out
the powers of $L$ can be bounded by $L^{o(1)}$ on increasing
plateaux. In particular the accumulated extra factor over
this interval is $\mathfrak p$. The $K$ summands are also
absorbed. This construction can be made before taking the
two physical limits using the actual lifts and the flat
history at the same depth. All comparisons are uniform late
in those limits. Compactness at fixed $j$ gives the indicated
coordinate matrices on the selected fields. If several limit
points of the auxiliary coefficients occur one takes a common
subsequence for the countable choices of $j$ and finite cuts.
The physical fields and their correlations are already fixed.

We detail how to use (5) on separated profiles without
increasing the exponent on $g$. Above $j$ the actual connected
arrays on two or more distinct labels and their emitted numbers
are bounded in total norm by $\mathfrak p M_{j,s}^{-D}$ for
any fixed $D$, as in Thin frame §2. The distinction between
total norm and rooted norm costs a fourth power and polynomial
cover factors. The exponent on a compulsory read is at least
$c M_{j,s}^{19/20}/b_j$ before decreasing it to pay for fixed
powers. The flat connected polynomials obey a corresponding
bound, which we verify next.

## 4. Several insertions

Use the connected flat polynomials $F_s(I)$ of Short (18)
from the same Wick starts. Above $j$ these are evaluated
on the given disjoint scaled profiles. At every root an
occurrence remembers the projected sites of its labels.
For a nonsingleton at least one such site is at distance
$c M_{j,s}-C$ from that root, since the scaled supports
are separated. Equivalently one can keep the full list
of sites until bounding the join which first connects
two previously disjoint subsets. Use (2) on a join,
retaining a spare exponential for this distance, by
taking the output rate a factor two smaller in (20).
The same estimate applies to a new scalar with the old
root retained until its cost has been charged. This yields
arbitrary powers of $M_{j,s}^{-1}$ on the forcing from
proper subsets. For clarity, these proper subsets only
need polynomial bounds. Singletons have them by (4),
with the fourth power from the number of ancestors,
and the other subsets are treated by induction. The
factor from the reciprocal rate is $\mathfrak p$.

For the linear part at $s\ge j$ one can use the same
spare exponential directly. In (2) use rate $\kappa/2$
on the preceding array and keep the other half to pay
for the distance. Thus when $M_{j,s}\ge L^{k_0}$ one
has multiplier at most $1/2$ even after inserting any
fixed polynomial weight $M_{j,s}^D$, by choosing
$k_0=O(1+\log\log x_j)$ sufficiently large. Below that
threshold the **short** iteration of (21) costs
$\exp(O((1+\log\log x_j)^4))=\mathfrak p$. There are
only a bounded number of joins on each array. This proves
the flat estimate. With profile positions kept individually
the total sums over them have the same bounds by the
absolute singleton sum of §3. One can therefore perform
the estimate prior to any cancellations in these positions.

Compare now to the actual arrays. At $j+K$ discard the
nonsingleton tails using a large $D$. From $j+K$ through
$j$ the singleton differences in (5) cost $\mathfrak p g$
times the stated polynomial factors. On a join of proper
subsets split the difference into one input difference
at a time and one comparison error on flat inputs. The
former uses Physical step (2) and the spare cover for the
whole read. In the latter the single-step estimate of
Thin frame §3 can retain half the spare cover or line
exponent. Indeed in the flat noise terms change one
covariance, open end or transport and bound the paths
with (20). In an unmarked hit keep the extra occurrence
on the same tree, with its small factor before summing.
In a seed or cut term use half the assigned exponential
for that factor. In each case the remaining cover connects
the projected positions, and its cost still bounds any
fixed inverse power of $M_{j,s}$. These terms therefore
cost at most $\mathfrak p g M_{j,s}^{-D}$ with any fixed
$D$ (using larger exponents on earlier bounds). A small
error in a singleton is supported on the original profile
descendants just as in Short §3. The linear propagation
of a difference in total norm costs $L^{-29/10}$ by
Thin frame §2. The one-step comparison on a flat
nonsingleton uses its already proved exponential-norm
estimate. This proves by induction that all joint arrays
at $j$, and joint numbers emitted above $j$, differ
from the covariantized flat ones by $\mathfrak p g$.

Here are details for the coarser side of the interval.
In $[j-K,j]$ there is no separation gain to use. The
flat arrays and emitted numbers are bounded in total
norm by $\mathfrak p$ throughout, also in the exponential
polynomial norm for the open arrays. To see this take
$A_s,B_s$ as in (3) for each fixed subset, now **without**
rescaling. The recurrence for $A_s$ is
\[
          A_s\le L^{-29/10} A_{s+1}+\mathfrak p
                                     +\mathfrak p g B_{s+1}.
\]
The middle term bounds the proper joins by induction.
The first line of (3) uses common-box recovery at each
root. One can again work with individual positions
and sum, with the norm inequalities summed by
Cauchy–Schwarz. The third line has an extra additive
$\mathfrak p$ from the same joins. Taking maxima proves
the bound, and the scalar estimate follows in one step.
Thus comparison by (22), with the actual linear return
on previously incurred errors, costs $\mathfrak p g$
also on this interval. Every new scalar is included.
The tail of the *actual* numbers below $j-K$ is at most
$\mathfrak p L^{-29K/10}$ by the total bound.

For the flat terminal cumulants, first note that the
actual total norm of open arrays at $j-K$ is at most
$\mathfrak p L^{-29K/10}$. Thus the terminal flat
covariantized norms are at most $\mathfrak p g$.
The first line of (3) and the polynomial covariance
moments give the same bound for every terminal Wick
contraction with at least one such array, by the
weighted recovery in the supplement §3. Over the
whole interval the sum of the flat joint numbers plus
the terminal cumulants is exactly the full covariance
calculation at $t$, by Short Lemma 3. On each singleton
the numerical prescription at $j$ cancels all the
numbers still to be emitted from it. For a flat Wick
column that is precisely the restoration of the omitted
constant up to the terminal error. For the actual
correlations the passage from numbers to centered
partitions costs $\mathfrak p M^{-14/5}$ by Thin frame
§2. The differentiated lines at $t$ on disjoint
profiles and the smooth sums have errors at most
$\mathfrak p L^{-2K}$ from their continuum limits.
This proves the separated estimate.

## 5. A coefficient at the merged root

We use a single smooth output shape $\psi$ with integral
one and moments zero through a sufficiently high fixed order.
The output coefficient space here is $V_{\le u}$ of
Generation §2, i.e. the full polynomial list with the
profile index zero, prior to quotient by the equations.
The same fields with profile derivatives are available on
inputs. Let $\mathcal L$ denote the tuning functional of
Generation (7) at level $j$ through $u$, using the corrected
linear return as in Local flux §3. We need its value on the
**whole** insertion. The packing identity of Local flux §2
applies to the new columns by linearity. At $j$ the open
part of the merged insertion differs by $\mathfrak p g$
in total norm from the covariantized flat conditional
moment. Indeed §4 compares every open block and every
emitted number needed in its partition expansion. On
regular terms, transfer to the common root costs
$\mathfrak p g$ by the transport estimate of Two scales
§2. The spare exponential pays for the extra root paths
as in Generation §3. Entries involving an exceptional
hit, including on reassembly of a clump, have the rare
bound of Local flux §3. The sign in the moment expansion
is that of the order of the exterior slots. The open
flat moment in Wick order at $j$ is obtained by all
cross contractions in full covariance at $t$ followed
by transport of the uncontracted slots. Its exponential
form norm is $\mathfrak p$ by §4 and the fixed-degree
Wick inverse.

Use as provisional output the polynomial coefficients
$d^*$ obtained by **exactly** matching the moments through
$u$ of these flat Wick polynomials. In these moments one
reads the polynomial inside Wick ordering. The comparison
map for the output is invertible. Indeed Generation §4
applied to the polynomial arguments from $j$ to $t$ gives
the same unipotent transformation, with one diagonal
power per input weight, for every test at $t$. In the
units of $j$ undo this common polynomial transformation.
The remaining moments are obtained from the linearized
stencils on polynomial arguments at $t$ and the full
cross contractions there. By Short Lemma 3(d) and the
supplement §5 they differ from the continuum Wick
moments by at most $\mathfrak p L^{-2K}$, including
quadrature and the Taylor errors of the open stencils.
In these units the output matrix is identity up to
this same error by the choice of $\psi$. In particular
$d^*$ differs by $\mathfrak p L^{-2K}$ from the free
answer. Exact matching before passing downwards avoids
multiplication of a fixed power error by a power depending
on the output cut.

Let $F_j$ be the remaining open polynomial inside Wick
ordering, with **all** those moments zero. At a coarser
level $s$ use its open image $F_s$. Its polynomial
moments still vanish through $u$ by the polynomial action
of Generation §4. This time there is just one root.
For $R_s=M_{s,j}$, on the interval $[j-K,j]$ we have
\[
                  \|F_s\|_\kappa\le\mathfrak p R_s^{-u-9/10}.       \tag{6}
\]
To prove it use the two norms of (3), multiplied by
$R_s^{u+9/10}$. There is no compact term with a prescribed
nonzero reading. The zero-reading factor in the second
line becomes $C_J L^{-1/10}<1/2$, and the correction
from true readings and the one-step comparison cost
$\mathfrak p g$ on the polynomial norm, now including
$L^{u+9/10}$. The maximum argument of (3) applies with
the initial bounds from §4. The Wick-ordered covariantized
array $U_s$ of this difference, with numbers removed,
therefore has the same bound. With $\mathscr T_s$ now
the one-root map,
\[
        \|U_s-\mathscr T_s U_{s+1}\|
                         \le\mathfrak p g R_s^{-u-9/10}.           \tag{7}
\]
This uses the flat noise composition at that step. Removing
numbers does not change open coefficients on a linear return.

We give the effect of (7) on $\mathcal L$ explicitly.
Use the one-root decomposition of Generation (6) with
the same transported lifts along the entire interval.
Stop the sum for the coordinate at $j-K$. With forcing
equal to the left-hand difference of (7), the partial
coordinate of the sequence $U$ is the coordinate of
$U_{j-K}$ transported back, of size at most
$\mathfrak p L^{-K(9/10-1/200)}$. A forcing at $s$
acts on this partial sum with norm at most
$\mathfrak p R_s^{u+1/200}$. Indeed the immediate
reading has this inverse cost, and the subsequent
complement decays at rate $u+1-1/100$ so the later
contributions in the sum form a geometric series.
Hence removing all forcing changes this partial
coordinate by at most $\mathfrak p g$. For the unforced
sequence the omitted tail is bounded by
$\mathfrak p L^{-K(1-3/200)}$ by the same complement
estimate. This proves $\|\mathcal L(U_j)\|\le\mathfrak p g$.
Since $\|\mathcal L\|\le\mathfrak p$, the actual merged
difference with output $d^*$ has that bound as well.
The matrix of $\mathcal L$ on one actual output with shape
$\psi$ has inverse norm $\mathfrak p$. For completeness,
take the old short comparison distance
$R=M_{j',j}\sim\exp((1+\log\log x_j)^{7/2})$ up to one
ratio. From $j$ to $j'$ the actual output and its flat
version differ by $\mathfrak p g$ in total norm by §4.
The common moment map on flat polynomials has both
triangular norms bounded by $P_j^C$ by Generation §4,
not a product of constants over the interval. The full
moments for the output, up to the error at $t$, are
therefore $S_*\operatorname{diag}(R^{-v})$ on its
coefficients. For a unit output with coordinate norm
$b'$ the actual moments in these rows are bounded by
\[
     P_j^C\big(R^{-u-1+1/100}+b'\big)+\mathfrak p g .
\]
For this bound project off the coordinate on the
one-root lifts at $j$, use the zero-coordinate estimate
of Local flux (4) and apply the moment reading to both
terms. The unscaled norm at $j$ here is at most $P_j^C$
up to the $\mathfrak p g$ error. To check this last
detail, the one-stencil proof of (3) has only powers
of $P_j$, $L$ and single-step constants in the bound
on the maxima. The compact data at $j$ use (4) with
$M_{j,j}=1$. The zero-coordinate induction then uses
a geometric sum with these same bounds. Since $P_j^C$
is $R^{o(1)}$ and $\mathfrak p g$ beats every fixed
power of $1/R$, this gives $b'\ge P_j^{-C'}R^{-u}$.
Solving the actual system thus changes $d^*$ by at
most $\mathfrak p g$. The filled-cell remainder of
Local flux (3) is unchanged. Its norm constants use
only the level-$j$ column bounds and the inverse just
obtained. This proves the asserted comparison for
merged coefficients.

## 6. Quotient, symmetries and charge

Use signed-equivariant stencils and homogeneous free
sections as in Thin frame §5. The new coordinates on
these sections are invertible on the physical quotient.
Indeed the separated testing matrices on the sections
differ by $\mathfrak p g$ from fixed full column rank
matrices by §4. There is no surplus dimension by Thin
frame (1). The projection from full coordinates onto
the chosen sections along null fields has the same
error bound by these tests. This uses only the restriction
to the sections for the inverse. The new and old quotient
coordinates differ by a change of norm and inverse norm
at most $\mathfrak p$: the forward estimate follows from
the actual data at $j$ and Thin frame (2), and the reverse
from the detecting tests in both coordinates. We obtain
[Filtered charge (3)](filtered-charge.md) with both bounds.
Choose the same stencils for each underlying weight at
all higher cuts. Taking a derivative on a profile uses
the same rule. Symmetry changes can be made compatibly
on these cuts.

We detail the rates in this assertion. Throughout, if a
finite system of exact linear constraints on a bounded
vector has matrices and right sides within $\mathfrak p g$
of fixed ones, that vector is within $\mathfrak p g$
of the limiting affine solution space whenever it is
nonempty. Apply a fixed left inverse off the kernel.
An intersection of kernels in a finite-dimensional space
needs only finitely many rows. The following applications
use separated mesh tests.

1. Derivatives in the normalized units have the free
   values up to $\mathfrak p g$ by differentiating
   the shapes and applying the detecting systems.
   The conserved current normalized by its own norm
   is within $\mathfrak p g$ of the unique free line
   by the divergence test of [Physical brackets §1](physical-brackets.md).
   The opposite phase is fixed by reflection, or one
   can transport the reflected stencils with the same
   profiles. In the shell readings the current error
   has the same order relative to the current norm.
   Its magnitude is bounded above and below by
   Physical brackets (4). The nonzero mixed translation
   entry there gives $||c_j|^2-a/c_0|\le\mathfrak p g$.
   Indeed the exact low-field bracket, in the new
   coordinates too, is (3) of that note. Hence the
   phased charge before free cancellation has error
   $\mathfrak p g$.
2. For the scaled stress tensor use symmetry, signed
   covariance, conservation and the translation flux.
   These linear tests have a unique free solution on
   centered fields by [Local rotations §§1–2](local-rotations.md).
   Boundedness follows first by division by the norm
   if unbounded. Therefore the error in that tensor is
   $\mathfrak p g$. Its angular shell readings in §3
   there, with the orbital action on the shapes
   subtracted, give the same estimate for the six
   generators on any fixed cut. The unit component
   can be read by including the empty exterior.
   Exponentiation on a bounded set of generators and
   compact averaging preserve the rate. The four axial
   characters use the triangular Gram argument of
   Filtered charge §2 with the new rate from §4.
3. The free cancellation uses only inversions near the
   identity, so all its matrices have the asserted rate.
   In particular $\|T_j\|\le\mathfrak p g$. The mesh
   charge here has the same limiting magnitude as in
   Two scales. The two mass directions for these new
   coordinates are the old ones up to $o(1)$ with the
   same scalar for both. One way to check the assertion
   is to use the axial regular flat mass stencils
   directly in (4). On weight three there are just two
   spin slots. Their open images have the prescribed
   constant readings $h_j^2 v_\pm$ by polynomial
   propagation, to error $\mathfrak p g$ from the
   covariantization and tails. There is no smaller
   reading. Thus the proof of Current size (1) applies.
The normalized product and odd shell operations in Two scales
§3 now differ from their free ones by at most $\mathfrak p g$
on the assigned finite spaces. Indeed all the fixed Taylor
terms there use §5, the normalized opposite charges and
derivatives in the preceding list. Use the chain rule (6)
there with error $O(M^{-9/10})$ and the translation chain
identity. After division by $t_j=\|T_j\|$ these errors
still cost at most $\mathfrak p g$, since $t_j\ge c g^2$
on a sufficiently large fixed cut by the current test.
Consequently $T_j/t_j$ satisfies the **linear** free
identities of [First (5)](../overlap_adjoint_20261205/reduced_differential_20261228/First.md)
up to $\mathfrak p g$. The kernel on each cut with upper
bound at least six is precisely the span of $\delta$
by First §4. The norm-one matrix has distance at most
$\mathfrak p g$ to that line. Reading $Z_v$ proves
$|s_j|\asymp t_j$ and the second estimate in (1).
For the lower bound in (1) take the product in Current
size (3). Its norm is at most $\mathfrak p g$ because
the free product vanishes. Thus $g^2/|s_j|\le\mathfrak p g$,
as required.

In particular $|\alpha_j/s_j|=g^{1+o(1)}$, with both
upper and lower estimates. This gives a polynomial
order to the parameter that was only known to tend
to zero in Two scales. The common error bound does
not yet estimate the individual components of the
product that lose two even letters.
