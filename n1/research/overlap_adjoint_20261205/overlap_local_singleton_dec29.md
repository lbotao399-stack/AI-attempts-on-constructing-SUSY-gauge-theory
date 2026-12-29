# A centered local variation with the measured links still present

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [6358d958ed7fe00b5da360548487d2c9ba5e6bc5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6358d958ed7fe00b5da360548487d2c9ba5e6bc5).

Use [Differential §§1–2](overlap_local_differential_dec29.md)
and its assumptions. Work at fixed selected period $d$ and
sufficiently late fixed retained level $t$, in full coefficient
variation on the original history from $t$ down, every exterior
slot at $t$ and the measurements below. Include the original
projections in the substitution and no invariant projection
on the tested outputs. All positions and choices can overlap.
The estimates use the original unmarked denominators.

## 1. A weighted absolute bound

Use the arguments and notation of
[Cuts (1) and (4)](overlap_breaking_multiple_cuts_dec28.md)
with no selected odd blocks. For one nonnegative invariant
fixed-site stencil $k$ of Differential §2 multiply the integrands
on the left by $k$. Both estimates hold with an extra
$C_\epsilon M^\epsilon\|k\|_{3/2}$, for every $\epsilon>0$.
In particular, without inspections or intermediate blocks,
for any bounded number of prescribed centered coordinates $I$,
with $T_{I,t}$ and $d\mu$ of
[Variation §1](overlap_joint_schedule_variation_dec26.md),
$$
       \mathcal Z^{-1}\int k\|T_{I,t}\|\,d\mu
                   \le C_\epsilon M^\epsilon\|k\|_{3/2}.          \tag{1}
$$
The norm on $k$ is still on the fixed stencil with product
Haar. No slot separation is required. An assigned output
multiplication costs $C_\epsilon M^{-5/2+\epsilon}$ per specified
column by Variation (7).

Use Cauchy–Schwarz on the two positive complete-line readings
with the weight $k$ in **both** measures. After color enlargement
of the prescribed lines insert $k$ on the left as one additional
square-zero mark in each reading. If the norm is nonzero, first
divide by it. By Differential (3) the first push of this extra
mark and all its joint terms costs an additional $C_\epsilon
M^\epsilon$. Decrease its one radius to absorb that factor
and $y^8$ before the induction of Cuts §2. This makes the extra
total and hit less than $y^{-6}$, including when there are other
microscopic coordinates. Indeed at $N$ there are boundedly many
such coordinates. Use their fixed-site sums and the total for
$k$, paying the hit of all further occurrences. There is no
extra raw slot or inspection. Extracted numbers carrying this
variable terminate their propagation. For the other terms its
support passes with the original spare cover. Subsequent
insertions of blocks use the same estimate (2) of Cuts, since
the older total cost remains small. The failure radii and the
bound $e^{-2\mathcal S}$ of Cuts (1) are unchanged. After
restoring radii the cost occurs just once on taking the square
root. This proves the first assertion, also for the projected
actions by the ordered reduction of Cuts §3. For short displacements
inside an unselected component use the reduction of
[Graph §6](overlap_local_pair_graph_dec28.md) on coincident
coordinates before the positive readings. Longer displacements
use the unselected bound with omitted inspections as there.
The case of zero norm follows by truncation or absolute continuity
of the original fine law.

We also need the following gain when $I$ contains a distinguished
coordinate at $z$ on the stencil or a bounded number of bonds
away, and every other coordinate is farther than $M^{1/2}$
from $z$ in fine bonds. Then the right side of (1) can be
multiplied by $M^{-7/10}$. This includes a lone coordinate.

To see it, in the positive reading receiving the pair at $z$
make that pair and $k$ **one occurrence**. Its first push has
the same extra cost by Differential (3). Its charge is two
modulo four. In this reading exclude connected meetings of this
occurrence with any other prescribed pair through the last step
ending at a ratio $a_s/a\le M^{1/2}/y^5$. The parent positions
at such a step are separated by at least $c y^5$. With a
spare cover the cost at the first meeting, including numerical
extractions, has the factor $\exp(-c' y^5/b_N)$, where
$b_N=\lceil(\log y)^2\rceil$. This pays all radius changes
below and all fixed powers of $M$ since $y$ grows logarithmically
in $M$. One may sum these first errors by (3) of Variation
at unchanged small radii and then restore the radii. In the
terms left, the occurrence gives no number by charge. Its total
contracts by $L^{-14/5}$ at ratio $L$ by Variation (2)–(3),
using a decreased initial radius also to pay the first step.
The accumulated ratio is at least $M^{1/2}/(y^5 L_N)$, with
$L_N$ the maximal step ratio. The complementary reading has
just the original weight $k$ and its bound (1) before the
square root. Taking the root of the first gain gives the claim
after absorbing fixed powers of $y$ and $L_N$ in $M^\epsilon$.
No density on the remaining paths has been bounded pointwise.

## 2. The local list

Use [Pairs §§1–4](overlap_local_pairs_dec28.md) without the
physical rows $U$. The remaining local labels are the sixteen
ordinary and corrected equation types in both chiralities,
with their actual fine site weights $a^{5/2}$ and $a^{3/2}$.
Use the combined square, the entire fine half form, the
adjoints on the extreme left giving output multiplications,
and the centered output. Use $B$ of Pairs §1, the numerical
source polynomial of **actual** equation to ordinary vacuum
pairs. There is no physical pair $P$ here.

Allow one additional occurrence of one of these two kinds.

1. An even local singlet on a fixed stencil with site price
   $a^2$, including any combination of at most two raw centered
   slots or assigned left adjoints there. Subtract the actual
   vacuum number of this occurrence times the identity at the
   same site, **before** summing. In the presence of adjoints
   use the ordered rule of Pairs §2 also for the number.
2. An odd local singlet of site price $a^{7/2}$ or smaller,
   with one raw centered slot or one assigned left adjoint.

In either case use bounded deterministic site profiles,
sum the site over the fine lattice and include its own
square-zero label. Its coefficient may have the one derivative
of Differential (1), with any bounded number of other
polynomially bounded stencil factors. All list lengths are fixed.
Other labels already used to form this occurrence do not appear
again. The slot convention is that no new direct contacts are
formed between raw centered letters. A direct contact, if present,
has to be included explicitly with its actual weights.

Allow the observed arguments and prescribed extra centered
coordinates of Graph §1, and $J$ prescribed output multiplications
there. These prescribed coordinates and columns carry no fine
site weights in this statement. In particular, one can read
polynomially many straight intervals and bonds, the full $W$,
the actual substitutions and the variables $A$ of
[Sites §1](overlap_breaking_multiple_sites_dec28.md).
Use [Transport §1](overlap_breaking_rays_graph_dec28.md) for a
bounded number of additional monotone matrix entries. When
there is **no** new summed occurrence one can instead insert
one derivative at a **prescribed** site, bounded by $k$ of
§1 with $\|k\|_{7/4}\le C(1+y)^C$. This is a multiplier on
the entire coefficient, also on the terms carrying $B$.

For a nonempty local list after multiplication by $e^{-B}$,
counting either new summed occurrence as a local label, the
variation of the coefficient is at most
$$
                  C_\epsilon M^{-1-5J/2+\epsilon}.                \tag{2}
$$
For an empty list omit the power $M^{-1}$. In the empty case
with a prescribed multiplier, the separation gain of §1
applies before any additional bounded readings. The constants
may depend on the list, powers in the observation bounds,
$t,d$ and $\epsilon>0$. Assigned left adjoints in the local list
are distinct from the $J$ prescribed columns.

## 3. Bounds on the restricted sums

We give the proof of (2), in particular the cancellation
needed even for a single new mark. Use $m_s=a_0/a_s$ and
$H_s=M/m_s$ as in Graph. Restrict each summed label separately
to all fine descendants of one specified site at $s$. For
$h$ local equations, $j$ local ordinary positions and
$n=h+j$, the price in powers of $M^{-1}$ at startup is
$u=3h/2+5j/2$. For a connected increment or a number on
its step of extraction the bounds per anchor, up to a common
$C_\epsilon M^\epsilon$, are
$$
\begin{array}{c|c|c}
\text{additional occurrence}&\text{bound}&
              \text{in terms of }m_s\\ \hline
\text{absent},\ n>0 &M^{-u}H_s^{n/2}
                           &M^{-n-j}m_s^{-n/2}\\
\text{even}&M^{-2-u}H_s^{1+n/2}
                           &M^{-1-n-j}m_s^{-1-n/2}\\
\text{odd}&M^{-7/2-u}H_s^{(1+n)/2}
                           &M^{-3-n-j}m_s^{-(1+n)/2}.
\end{array}                                                        \tag{3}
$$
Ignore the subtraction on the even singleton until factoring
the numerical exponent. Apply Differential (3) on the combined
ordered raw list. Each fixed number of slots uses the two
moments and six derivatives of Restricted. At the first step
all site choices per parent and all stencil enlargements cost
a subpower. For the rest use Pairs §3. The child count gives
linear powers one for even and $1/2$ for odd. Each exponent of
$H_s$ in (3) dominates the required power in its parity.
At a joining the exponents add. There are boundedly many
joinings, the scale polynomials on those steps are subpowers,
and the pre-ratio constants in the linear bounds on any
interval cost $C_\epsilon M^\epsilon$ by the increasing
ratios of the original schedule as in Pairs. This gives (3).
For restricted descendants the same bounds hold for the sum
over output anchors at $s$ because the support must contain
the assigned site of one of the labels. Use its spare cover
as in Graph §2.

Sum the numbers through arrival at $s$ using at most
$C_dm_r^4$ anchors at level $r$. For the even occurrence
with $n>0$ the parity requires $n\ge2$ even. The total bound
apart from the same loss is
$$
      M^{-1-n-j}\max(1,M^{3-n/2})\le M^{-1}.
$$
For the odd occurrence $n\ge1$ is odd, and the corresponding
bound is
$$
      M^{-3-n-j}\max(1,M^{(7-n)/2})\le M^{-1}.
$$
With neither occurrence Pairs (5) gives $M^{-1}$ for an
ordinary pair and at least $M^{-2}$ for $n\ge4$ even. The
remaining cases require the actual numbers.

* For an elementary pair the difference of the extracted
  exponent and its vacuum number costs $C_\epsilon
  M^{-2-j+\epsilon}$, by continuing the pair increment and
  the two singleton increments from $s$ as in Graph §2.
  This uses the zero vacuum on two equations and the exact
  $B$ on the mixed pair. No ordinary pair is subtracted.
* For the even singleton continue **its one remaining
  increment** from $s$ to the vacuum. Its bound is
  $C_\epsilon M^{-1+\epsilon}m_s^{-1}$. Indeed (3) gives
  this sum at $s$. The single distinguished sum thereafter
  has no child count, the linear powers are negative,
  and numbers end a branch. At $t$ use the fixed output
  bound. The unmarked vacuum equals one, so this continuation
  is exactly the difference of the full vacuum number
  and the number already extracted. The equality holds on
  every descendant restriction by linearity. At $s=N$
  its one-site version costs $C_\epsilon M^{-2+\epsilon}$
  by Differential (3) and this same continuation.

In particular the uncentered singleton number summed over all
sites can cost $C_\epsilon M^{2+\epsilon}$. Estimating its two
appearances separately after summing would not give (2).

## 4. Measured comparison

Use the one search of Graph §§3–6 with no physical label.
Include the new summed position and its dummy site in every
term carrying the singleton subtraction. Include every
prescribed stencil among the observation windows. Here are
details for the derivative and the support count.

* For the long substitutions and the small-radius comparison
  one may first truncate the singular factor at $M^D$ for
  sufficiently large fixed $D$, retaining its covariance by
  cutting off on the full invariant majorant. Indeed
  $$
  \|k\mathbf1_{k>M^D}\|_{3/2}
                  \le M^{-D/6}\|k\|_{7/4}^{7/6}.
  $$
  Before the comparison expand the bounded number of labels
  by site and use (1), also on the subtracted vacuum numbers.
  All costs other than this factor are bounded by a fixed
  power of $M$, by Variation (7), bounded stencils and the
  finite degree. This gives any prescribed inverse power of
  $M$ for the discarded part by choosing $D$ first. Use the
  truncated vacuum number for the truncated occurrence.
  The long substitutions of Transport and the small-radius
  errors of Graph §5 allow any such fixed polynomial price.
  For the **pure** coefficients on each release use (3)
  with the original integral bound, independent of $D$.
* At the initial level $r_0$ of Graph §2 the tuple count
  is a subpower. At each stage use the one union of clean
  tests, retaining the failure demand otherwise. Every
  released site uses all its descendants. The extra fixed
  radius around its fine root enlarges the ancestor by a
  bounded distance, absorbed in the same separation margins.
  At a success the suppressed raw groups are replaced by
  their regular coefficients on that level as in Graph §5.
  The ordered adjoint sublist and the centered sublist
  precede the projected lists as in the
  [Pairs review §1](local_pairs_review_dec28.md).
  Any connection to a distinct group or an unreleased
  observation before the cut spends the same large cover
  as in Graph. The only new numerical subtraction is on a
  singleton. It never crosses components. A $B$ crossing
  between components vanishes because its two sites must
  coincide.
* On a success combine the numerical exponential with
  its restricted subtractions before estimating any
  products. Each nonempty block, numerical or not, now
  pays $M^{-1}$ by §3. At the terminal level the same
  power follows from the raw site weights and the
  single-site subtractions. If the derivative is terminal,
  or a prescribed multiplier, keep its majorant inside
  the absolute integral. Reassemble the measured tests
  as in Graph §6. Use (1) in its version with the
  unselected blocks of Cuts and all failures. The
  $e^{-2\mathcal S}$ there absorbs the $e^{\mathcal S}$
  in Graph (4), with $\mathcal S$ the sum of the failure
  exponents. Any loss for the bounded number of insertion
  levels is a subpower. The raw adjoints at the extreme
  left can leave as columns, discarding the column gains
  on local labels and retaining them on the prescribed
  $J$. This uses no fixed physical separation between
  locations of the local labels.

At least one block is nonempty in the coefficient in (2).
The finite partitions and the subpowers incurred above give
(2), taking the losses small enough for the requested final
$\epsilon$. The empty case follows from (1) directly.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
