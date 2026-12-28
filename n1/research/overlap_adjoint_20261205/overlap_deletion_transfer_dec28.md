# A single retained adjoint index in the actual integration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Tree §§1–2](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Wave §§1–3](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.
* [Pair (1)–(5)](overlap_deletion_pair_dec28.md)
  **534909825119a6cc136493dd62b69b50433937ab**.
* [Transport §§1–3](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Columns (1)–(3)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Step §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Regular (1)–(2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Breaking (1), Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Integration §§2–5](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Channel §§1–4](overlap_channel_step_dec27.md)
  **328d10ad20e7a524510b4b4fa05ad884f96c83eb**.
* [Integrated §§2–5](overlap_regulator_step_dec27.md)
  **5cdfc0906422c190f402475b07b9f321b0151269**.
* [Match §§1–3](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Mixed §§1–3](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Generated §§2–3](overlap_occupied_generated_dec24.md)
  **a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb**.
* [Rectangular (2)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Integrand §1](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.


## 1. Assigned roots

Use the fitted history of Step, with $j=J_{s+1}$,
$L=L(j)$ and with the constants and delays of
Regular §1. Use one extra passive adjoint slot in
Transport. Keep even ordinary parity. Assign each
coefficient to its passive site itself, and, for a
fixed passive output site, sum over the fine sites
and paths of its row of $S$. The two spin indices
are those of Tree (1), with the test spin carried
back in the local spin trivialization along the
same paths. In this calculation the resulting
object is a matrix on the spin fiber. The two
spin transition signs along each such path cancel.
All active slots continue to use the four
antiperiodic transitions, including in their
ordered contractions. We treat the original
test separately at the end of the argument.

Write $T_s$ for this linear operation on a marked
increment of the full exponent, including the
**actual** passive column $e^{z_s/2}S$ and the
factor $L^{1/2}$ of Tree (2). It acts on all
lists including branches under repair as in
Transport §3. Thus on a specified path the
absolute scalar weight apart from the wave
is $L^2$ times the probability of that path.
It includes all fine integrations over the
occupied ket, the gauge variables and the
ordinary tags on this very column. An external
slot survives even with no ordinary output.
No numerical extraction is made on these lists.

Use the supremum over the prescribed passive
root of the assigned norms of Transport §2
with two position moments, six normalized link
derivatives and the exceptional value norm.
Take cover exponent two and the prescribed
extra reserves before the short changes. For
an ordinary unscaled insertion $D$ at level
$s$ use
$$
             \|D\|_{*,s}=\|D/t_s\|_s .
$$
The factor here is a measuring unit only.
In particular $T_s$ does **not** incorporate
the ratio $t_s/t_{s+1}$. Use the aligned regular
short part at the passive root. Write $P_s D$
for its linear curl coefficient on no ordinary
slots in ordinary link units at identity, as
in Tree §2. In the proper rotation covariant
channel of Tree it is a scalar, normalized to
one on the clover with those spin factors. At
the bare end the same test uses the aligned
short bare stencils. Then
$$
 \begin{aligned}
 |P_sD|&\le C_j\|D\|_{*,s},\\
 \|T_sD\|_{*,s}&\le C_j\|D\|_{*,s+1},\\
 \|T_sD\|_{*,s}&\le (C_j/L)\|D\|_{*,s+1}
                              &&\text{if }P_{s+1}D=0 .
 \end{aligned}                                                     \tag{1}
$$
At the top the bare cost includes the separately
priced failures as in Breaking, Lemma 1. For
the first inequality use the linear potential
at the assigned root for a constant curl.
Its growth is at most linear, so one normalized
direction and the factor $1/t_s$ suffice.

Here is the change to the proof of Transport
(2). At the prescribed passive output the new
center is at most $2(j-1)$ coarse units from
the old projected center. Translated orders
and lifted ties are treated identically.
The input derivative anchors and moments at
that parent therefore change by at most a
fixed factor for the leading argument map,
using $(1+d/L+2j)^2$ at old distance $d$.
Enlarge the read set by the column and its
genuine smooth extension as in Transport
§3 before any cover estimate. The extra
guards fit the common ball after delay.
For each specified displacement take the
old one-occurrence bound **without** the
external sum of Transport (4), then sum the
probabilities of the row, of total one. Use
this also for the full marked hit with
other unmarked occurrences, first rooting
the connected sum at that specified fine
site. Fixed derivative-anchor losses away
from the principal operation cost the same
polynomials as in Transport §3. This implements
the new assignment without a further $L^4$
factor. In these estimates $t_{s+1}/t_s\le1$.

Specifically, the nonprincipal, guard, tail
and wave errors are below $L^{-j-2}$ before
$L^2$, by the single distinguished occurrence
in Marks §3, Step §2 and Transport §3. Any
contracted pair gains the two weights of
Columns §2, and on long supports of cover
$n\ge\lceil L^{1/3}\rceil$ use the spare
$e^{-c n}$ against $L^3\le n^9$. An open
ordinary pair costs $C_j L^{-3}$ by Spin
history as used in Columns. Further ordinary
ends use the unused geometric gain. A positive
derivative on the passive transport or its
departure from identity on the regular chart
has a weak factor as in Transport. These
contributions all meet the last bound in (1).

For the remaining short, zero-slot terms use
a common lift at the fine passive root. Resolve
the color tensor before taking absolute values.
At flat links it vanishes. Its differential
kills gradients. The deterministic row in
the normalized fine logarithm and each leading
first variation have constant part of cost
$C_j/L$, affine part of cost $C_j/L^2$ and
remainder $C_j/L^3$ by the two differences
in Columns §2. For distances $d>L$ divide
the row, constant and linear bounds separately
by $(1+d)^2$. Errors in this replacement,
higher variations and densities use exactly
the inner range and complementary tail of
Columns §2 and Transport §3. If the reading
vanishes, the first differential kills the
affine part as well. In a second differential
a constant argument is the gradient of a
linear site potential zero at the fine root.
The differentiated gauge identity of Columns
§2 therefore gives the further weak factor
$C'_j(1+b_{s+1})^{C'_j}t_{s+1}$ on that
term. This holds for an adjoint at the root
because the gauge is the identity **at**
the root. Two nonconstant arguments already
cost $C_j L^{-4}$. Three or more arguments
cost $C_j L^{-3}$. These statements concern
Taylor at zero for at most two arguments.
For the remainder use the third derivative
or, with three to six differentiated arguments,
the actual derivatives, on the domain of
Columns §2. Thus no derivative of order
seven on a general increment is required.
The affine cancellation applies to the
summed short input at that fine site. The
common-ball convention below puts all those
terms on the same output lift. Without that
cancellation the cost is $C_j L^{-2}$.
Multiplication by $L^2$ proves (1).

Use the marked short placements of Channel §1,
now about the receiving passive site. In
addition to the projected short input allow
the passive displacement just bounded and
a connected list through two further short
elementary vertices. The new radius in units
of $b_s$ is bounded before choosing $L$,
since a previous radius contributes at most
twice its multiple divided by $L$, and the
finite inspection lengths fit by delay.
Require these guards inside the outgoing
short cutoff at both possible receivers.
A change of mask keeps both its signed
correction and its guards. A long or exceptional
piece retains its own estimate regardless
of the new location. These are linear placements
on the full arrays independent of the interval
or the input coefficient. For the bare kernel
of Tree (1) make the block cuts of Rotation
and Breaking, Lemma 1. Its long part retains
the two signs if completed in a Taylor array.
The raw collar has no new indicator.

## 2. A summable error on one step

On an interval $[l,r]$ of Pair take $G_s,H_s$
of Pair, with the stationary history of that
interval. Write $D_s$ for the following actual
regular representative of their sum. Complete
each jet covariantly by endpoint transports
and based curvatures in order of degree as
in Tree §2 and Match §1. Project excitation
slots on evaluation. Include the projected
first jet when subtracting the lower-degree
completion of the pair. Cut connected lengths
at $\delta_j b_s$ in the common ball after
the rates have been chosen. At a bare start
one may take a cut representative there,
retaining the full raw difference in (1).
These choices give
$$
   \|D_s\|_{*,s}\le C_j,\qquad
              |P_sD_s-1|\le C'_j/x_s .                             \tag{2}
$$
Indeed each based curvature, with any of its
normalized derivatives, costs one weak factor
times powers of length. The first three jets
of $G_s$ use the pre-ratio bounds of Tree and
the two moments at the root. For $H_s$ use Pair
(5), including its flat pair of cost at most
$C'_j h^2/(x_s t_s)$ in this norm. With delay
this is below one. The omitted jet tails cost
$C'_j e^{-c'_j b_s}$ before weak division.
For the direct reading the ordinary scalar
linear coefficient of $H_s$ costs $C'_j/x_s$.

With $b_{F,s}$ from Paths as used in Pair define
$$
            \lambda_s=1+z_s/2+b_{F,s}/\beta_{s+1}.
$$
We claim in these same placements
$$
  \boxed{\displaystyle
     \|T_s D_{s+1}-\lambda_s D_s\|_{*,s}
                  \le \frac{1}{x_s S_s^{1/2}}.}                   \tag{3}
$$
Only the constant portion of the weight and
index is used for (3). There is no restriction
on $x_r/x_l$. All measured units in a step
refer to its own two levels.


## 3. The smooth comparison through third order

Use $g=x_{s+1}^{-1/2}$ and the scale polynomial
$p_s$ of Regular. Work before division by $t_s$
and before the scalar wave $e^{z_s/2}$ of the
passive column. First omit the residual unmarked
interactions and the active wave from the
comparison. Include their full contribution
in §4.

For $G_{s+1}$ use the fixed-link insertion
$F$ of Pair. Relative to the unmarked integrand
this is simply multiplication, with no ordinary
contractions into the insertion. Grade a link
argument and a Gaussian displacement by one,
the classical coefficient $\beta_{s+1}$ by
minus two. The mark starts at one. On the
same short lists as Channel §3 keep all
terms through degree three. The remainder
costs $p_s g^4$, also through six output
derivatives. We recall the details needed
for this use.

1. The ordinary derivatives of the completed
   mark cost fixed powers of length on the
   chart and the paths of §1. In each omitted
   Taylor term with fewer than four arguments
   differentiated, expand in the remaining
   arguments up to the integral remainder
   with four. Otherwise the differentiated
   arguments already cost four weak factors.
   Count an argument with several derivatives
   only once. For the elementary unmarked
   terms use the rescaled connected expansions
   of Channel §3, at a single distinguished
   root with the scalar probability weights of
   §1. Each additional degree costs $p_s g$
   with the fixed one-step polynomial. Three
   additional degrees suffice, so the bound
   after the grade cut is $p_s g^4$.
2. A change to the common short chart uses
   the old mask on the discrepancy, as in
   Channel §1. Give every product of means on
   the same union the same transport and chart
   as the joint moment. This uses exactly
   the same list of slot positions, with
   missing summands entered as zero. Seeds, repairs, cut tails and
   profile losses cost at most
   $$
    g^{-C'_j}p_s
      \left(e^{-c'_j b_s}
        +e^{-c'_j S_s^2/(1+b_{s+1})^{C'_j}}\right)
   $$
   on the terms requiring comparison, by
   Integration §§2–4, Transport §3 and
   Generated §§2–3. Use Regular (2) to put
   these below $g^4$. In restoring the
   unrestricted Taylor coefficients use
   the joint marginal on the entire read
   set **before** removing any profile.
   For the one, two and three labelled
   vertices all disconnected contractions
   cancel by $1-1=0$ and $1-3+2=0$ as in
   Integrated §3. Restoring the ideal affine
   center and covariance costs $p_s e^{-c'_j b_s}$
   by the connected three-vertex estimates
   there. In particular the affine center
   through degree three needs at most two
   derivatives on its inverse, since its
   right side vanishes at the origin. For
   $q$ classical vertices and $k$ pairs,
   the raw term with coefficient
   $\beta_{s+1}^{q-k}$ requires external
   degree at most $3+2(q-k)$, at most
   seven prior to the disconnected
   subtractions. The coarse Taylor
   remainders have the same $p_s g^4$
   bound. Two marks are never used.
3. At fixed tags the ideal connected
   answer is the stationary value through
   degree three and (1) of Pair divided
   by $\beta_{s+1}$. To check the change
   of center in this assertion, first
   work on any finite matched auxiliary
   torus and with actual Taylor germs.
   In the fine slice localize as in Pair §1.
   Set $B=\epsilon b$ and
   $\beta_{s+1}=\epsilon^{-2}$ temporarily.
   The two expansions of this same quotient
   about its affine and stationary centers
   through $\epsilon^3$ agree. Indeed their
   centers differ by $O(\epsilon^2)$ by
   Mixed (2). After scaling the integration
   variable this is a smooth translation of
   order $\epsilon$ and both Gaussian
   quadratic forms at zero are the same.
   A smooth change of coordinates to left
   increments includes its Haar Jacobian.
   One can differentiate the scaled integral
   through degree three under a common
   Gaussian bound. To see this shrink the neighborhood
   so its Hessian has at least half the
   positive lower bound at the center, take
   out the stationary value and use the
   integral second derivative remainder in
   the scaled classical action. Derivatives
   have only polynomial losses in the scaled
   variable at each finite dimension. Changes
   of the localization are exponentially
   small. This proves equality of formal
   coefficients without transferring any
   dimension-dependent bound. In stationary
   coordinates the odd centered moments at
   orders one and three in the noise at
   **fixed** $B$ vanish. What remains is
   exactly the stationary value and the
   covariance coefficient through linear
   external order. Equivalently the terms
   with $q=k$ are Integrated (5), and those
   with $q-k=-1$ are (1) of Pair. This
   accounts for the change of Hessian and
   the cubic shift once each.
4. At the marked root these conditional
   coefficients are independent of tags
   through the displayed orders by Pair §1.
   In the actual ratio of tag averages the
   lower conditional marked coefficients
   also occur in connected products with
   the unmarked ones. Subtract their
   tag-independent values only after
   including zero covariances on the
   entire common ball, as in Mixed §3
   and Integrated §3. Independence on
   disjoint tag lists bounds the remaining
   number of placements by a fixed power
   of $1+b_{s+1}$. The resulting discrepancy
   remains bounded by $p_s e^{-c'_j b_s}$.
   This step is local at the passive root,
   with the paths and tree rotations sharing
   the same choices as the occupied input.
   No independent average of a column
   has been used.

For $H_{s+1}$ the ordinary coefficient already
costs $C'_j g^2$. At fixed gauge links use
Rectangular (7) for its full image on the
displaced wedge. The constant, with its
contractions and its two-open term, is
independent of all the fluctuation coordinates.
It cancels from the cumulant with one
unmarked first degree. This cancellation
in the exponent uses the common transported
copy on the output rectangle, retaining its
linear change on adding it back, as in
Match §2. The first link terms use the
mean of the linear fine argument, precisely
the stationary linear lift. The change from
the affine correction and the quadratic
remainder in this calculation cost $p_s g^4$,
including tag changes, by the first two
bounds above with just two arguments needed.
This gives $\mathcal T_s^G H_{s+1}$ through
linear order.

Consequently, up to $p_s g^4$ in the undivided
norm, the sum of this calculation is the
representative of
$$
   G_s+\mathcal T_s^G H_{s+1}
                   +Q_s^{\,G}/\beta_{s+1}
       =G_s+H_s+(b_{F,s}/\beta_{s+1})G_s                         \tag{4}
$$
with the last $G_s$ used through degree one.
The omitted higher terms multiplying the
inverse coupling also cost $p_sg^4$.
So does multiplying $H_s$ by this last
coefficient. All Taylor equalities in (4)
use the projected slots and actual path
jets before undoing the common frame.


## 4. Full residuals and the wave

Work at the physical coupling. With $E_{s+1}$
the full regular input after the unmarked
extractions, we prove the following bound
for the omitted terms of §3, still before
the passive wave, in the undivided norm,
$$
       C'_j(1+b_{s+1})^{C'_j}\,g
                 \big(\|E_{s+1}\|+|z_s|\big)+p_s g^4 .             \tag{5}
$$
The factor $g$ in this formula replaces an
estimate by $t_{s+1}$.

Mark one occurrence of $E_{s+1}$ or one
change in the **active** wave. The latter
uses the common analytic disk of Integrand,
with the flat scalar removed. Hard arguments,
exceptional entries and changed tests have
the earlier forced estimates of Channel §2,
Integration and Transport. By Regular (1)
the marked occurrence costs at most $p_s g^2$.
With $H_{s+1}$ or with a second small
occurrence and $G_{s+1}$ the total cost
is already at most $p_s g^4$, by the
geometric distinguished-hit bound of
Channel §2. Higher powers of the wave
satisfy the same bound. The active wave
does not change $F$ at fixed links, since
$F$ multiplies the entire unmarked ket
and has no active slots.

Thus the only remaining term uses $F$
to degree one with a **single** unmarked
change, in the logarithm. Replacing the
rest of $F$ by its remainder costs at most
$p_s g^4$. At fixed links a product with
$F$ has no Wick crossing to it. Hence the
term is a covariance, coefficient by
coefficient, including all internal
contractions and open slots of the other
factor. This applies even if that input
does not have a Taylor approximation at
ordinary unit link scale.

For precision take the union marginal on
the actual read lists at fixed tags and
remove the extra interior profile of the
mark with its tail estimate. Keep the
other factor $E$ with its own profiles,
as in Integrated §4. For each such decorated
term assign both means and their joint moment
to the same union, including their masks and
any crossings internal to $E$. For the tag
covariance include the full common short
ball of the linear mark in this union. Insert
zero terms for disjoint marginal lists on that
ball before grouping the conditional linear
means. This gives a common placement for the
sum on the mark, without changing the chart
on the support of $E$ away from the mark.
Additional masks local to the mark have the
signed compensation of §1. The union costs
at most the original compressed cover for
$E$ plus the bounded cover of that ball
and its guards. A disjoint pair with all
reads independent has zero joint cumulant
before and after this grouping. Use the notation
$a=\bar a_{\rm cut}(B)+gZ$ there. On
this list with the full normalized
marginal,
$$
       \operatorname{Cov}_{Z}(F_1(a,B),E)
             =g\,\mathbb E_Z\big[((\partial_a F_1) Z) E\big].       \tag{6}
$$
Here $F_1$ is linear in $a,B$ and
$\mathbb E_Z Z=0$ also at the perturbed
coarse arguments. The deterministic part
at this order is independent of the
fluctuations, which proves (6) even for
an exterior-valued $E$. The shorter marginal
when this part is pulled out is exactly the
one of $E$. A tag covariance of conditional
means costs $p_sg^4$ by Integrated §4 since
the stationary linear marked expectation
is tag independent, and the difference
from it costs $p_s(g^2+e^{-c'_j b_s})$
before multiplication by the other input.

Use the absolute first moment on the right
of (6), **without** a derivative of $E$
in $Z$. Covers larger than $(1+b_{s+1})^2$
and longer attachments use the spare
exponential first, as in Channel §2.
On the remaining unions, counting overlap
positions, taking the required moments
in $Z$ and changing anchors cost fixed
powers of $1+b_{s+1}$. At fixed $Z$ the
first sensitivity into normalized input
units costs a multiple of $t_s/t_{s+1}$
plus a weak factor times a polynomial
in the lists and $Z$. Higher sensitivities
have the latter bound. Derivatives of the
normalized density at fixed $Z$ differentiate
the covariance and have the same estimates
by Integration §5. There is no held
coordinate on this calculation. Thus six
output derivatives require at most six
on $E$. The ordinary slot bounds and
summability for arbitrary incoming degree
are those of Channel §2 where the open sums and
the two gains on each contracted pair
pay for the incident placements and fixed
numbers of differentiated factors, also
for the first wave change. The remaining
profile changes are on the discarded tails.
No power of $S_s$ is required outside the
weak factors. This proves (5).

Restore the passive $e^{z_s/2}$. Its
linear term is included in $\lambda_s$,
and all products with another correction
or a further wave count at least four
weak orders or carry $|z_s|^2$ on $D_s$.
Divide (4)–(5) by $t_s$. Since
$t_s\ge g S_s$, $S_{s+1}\le 2S_s$,
Regular (1)–(2) give the bound
$$
 C'_j(1+b_{s+1})^{C'_j}\,
                   \frac{g^2 S_s^{1/32}}{S_s}
                 +p_s g^3
             \le \frac{1}{x_s S_s^{1/2}} .
$$
For example require the first prefactor
below $S_s^{1/16}$ and $p_s g^{1/2}\le1$
for the final polynomial. The two strict
power margins absorb the fixed constants
after delay. This proves (3), on the
original iteration and with the unmarked
fits fixed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
