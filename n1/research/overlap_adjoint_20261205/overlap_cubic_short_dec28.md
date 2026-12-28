# A single remaining fermion or a gauge scalar in a separated microscopic region

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **c39759e0eb7bb72e81b526037492e26dd45146b7**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Count (1)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Projection §§1–6](overlap_cubic_projection_dec28.md)
  **4c37fdd332e5340d13ac04b75fa64ee323406e7e**.
* [Hits §§2–4](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Cover (2)–(7)](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Number §3](overlap_coincident_marks_local_dec26.md)
  **63265d27875b070485be750f12df15deb2480396**.
* [Rows (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Action §§2–4](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Mesh (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products (1)](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Averages (1)–(2)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Triple (2)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.

## 1. A bound at fixed placements

Use the local singlets of Projection §1 with all chains through
$\lceil\sqrt y\rceil$ blocks and their tails shorter than
$h_c=\lceil y^{4/3}\rceil$. Bounded fixed multiples of this
tail length are allowed. Use $a=a_N$, $M=a_0/a$, $y=x_N$,
$m_r=a_0/a_r$ and $H_r=M/m_r$. Keep the whole output and
history $A$ of Rows at fixed $t,d$. The singlets are at
mutual fixed positive physical distances and at fixed positive
distances from all separated physical row supports still summed.
Keep also the fixed smaller gauge windows of Projection, with
centers at least $M^{2/3}$ fine bonds from the singlet centers.
The windows need no separation from the physical rows or from
each other. External numerical multipliers may depend on all
these placements.

Factor out the absolute grouped coefficient bounds in Count (2).
In detail at two hits take the site price $C a^{5/2}$ and at three
$C a^4\beta_N^{-1/2}$, with the summable chain majorants of Triple
(3). One may keep $\beta_N^{-1/2}$ also at two hits. Use the
grouped operators before bounding derivatives. A polynomial in
$1+y$ in finitely many derivative and moment costs is harmless.
For a normalized three-hit singlet $Y$ write $\mathbb E_0Y$ for
its scalar mean in the original unmarked vacuum. Thus
$|\mathbb E_0 Y|\le C$ with bounded value envelopes. For a two-hit
singlet keep its normalized one-slot insertion.

Let $p$ count two-hit singlets and let $\nu_A$ include these
normalized factors, all three-hit singlets, the gauge windows
and the remaining physical sum. Use $\nu_A^0$ for the same
coefficient omitting the hit singlets altogether. In this
section the order is the induced order after factoring out
the shifts, with their shuffle already recorded. For every
$\epsilon>0$ we have

$$
 \boxed{\begin{aligned}
 p\ge1:\qquad &\|\nu_A\|_{\rm TV}
                    \le C_\epsilon M^{-7p/4+\epsilon},\\
 p=0:\qquad &
 \left\|\nu_A-
      \left(\prod_{\substack{Y\\\mathrm{three\ hits}}}
                  \mathbb E_0Y\right)\nu_A^0\right\|_{\rm TV}
                    \le C_\epsilon M^{-3/2+\epsilon}.
 \end{aligned}}                                                    \tag{1}
$$

The second assertion concerns the difference after integration
to $t$. In particular there is no bound by a small constant
on the absolute microscopic fluctuation of a single $Y$.

## 2. A singleton above the observation level

Use one insertion at a fixed placement with its own square-zero
variable, odd for the one-slot insertion. Its pure integrated
increment at a level $s$ includes the regular and exceptional
parts, with the numerical exponent retained separately. Consider

$$
                 M^{1/2}\le H_s\le M^{3/5}.                       \tag{2}
$$

The following estimates use the total sum over anchors, with
the slot weights of Local and any of the fixed output cover
reserves required in Rows. For $w=7/2$ for the one-slot
singlet and $w=3$ for the gauge singlet the nonscalar cost
at $s$ is bounded by

$$
                         C_\eta M^\eta H_s^{-w}                     \tag{3}
$$

for every $\eta>0$. Here nonscalar means after extraction of
the numerical exponent, including all exceptional entries
left in the packing.

Indeed the proof of Hits §4 before summing the placements
uses the single distinguished occurrence of Cover. Its initial
cost at the reduced exponent $y^{-2/5}$ is at most
$C y^C\exp(C y^{14/15})$ with the site prices removed.
Keep the actual derivative chains, the incident tests and their
fixed thickenings in the connected cover. Six derivatives
and the second moments cost only the indicated polynomial
by Hits. At a held exceptional argument use its value.
With $m_*=\lceil\log_2(2y^{2/5})\rceil$ the first $m_*$
steps through the full cover exponent cost at most
$(1+C y^C)^{m_*+1}$. Both logarithms, and $\log H_{N-m_*}$,
are $o(\log M)$ by Mesh (3). These estimates concern one
pure insertion. No step with two incoming long supports
has been estimated by the one-occurrence rule.

For the rest take the total-root estimate of Local §2,
without a child count. A remaining gauge singlet after
scalar extraction starts at weight three, an odd singlet
at $7/2$. The pre-ratio product costs $C_{\eta'}M^{\eta'}$
by Number §3 and Count §1. Take the stronger cover reserve
on the last step, as in Action §2. Reducing the intermediate
losses proves (3) uniformly on (2). The one-slot insertion
has no number by parity. Write $c_s$ for the accumulated
number for one $Y$. Continuing the other increments to
the empty output gives

$$
                 |c_s-\mathbb E_0Y|\le C_\eta M^\eta H_s^{-3}.      \tag{4}
$$

Indeed the remaining cost (3) tends to zero and fits the
small-input estimate of Flags (2) with no inspections.
A previously extracted number multiplies the unchanged
unmarked measure. Testing the empty output and integrating
the remaining history gives its value with coefficient
one, since the draws have mass one and the denominator
is the original vacuum. In particular $c_s$ is bounded
even though the first-step absolute estimate on numbers
alone allowed a subpower loss.

## 3. Choosing the levels by the actual flags

At each singlet take the levels in (2) in order from coarse
to fine. At every such level inspect the ball of radius
$R=\lceil y^K\rceil$ around the ancestor of the prescribed
placement, using the flags of Rows §2, with the exponent
chosen as there for all window costs. Split by the first
success, retaining every earlier failure. There is exactly
one prescribed ancestor at each level. In particular there
is no fine descendants sum for this choice. At all these
levels $x_s\ge c y$. Failing throughout (2) costs less than
every fixed power of $a$ by Flags (1) on a logarithmic
interval of length $(1/10)\log M$ with the end jumps
allowed. For this error expand every other original sum
and use the face and chain truncations of Rows §2. The
bounded windows and fixed letters, their polynomial costs
in $M$ and all the site counts are allowed by this error.
Use a union bound on the fixed number of such failures.

For each remaining tuple also use Rows (2)–(3) on the
untouched physical sums. Include the singlets among its
fixed windows. They cannot affect physical eligibility at
any tested level, by the positive distance of the physical
supports. Perform the signed replacements of Rows §3 in
order of the cuts, from fine to coarse, including the new
success levels. The replacement at a singlet is its pure
number plus the action $E_P$ of its pure regular increment
at the chosen level, on the ket omitting that singlet.
Keep the assigned origin, every sign and all tests.

Here are the separation and size checks for this use of
the replacement. At an inspected level of (2) the ancestor
of any smaller gauge window is at distance at least

$$
                     c M^{2/3}/H_s-2
                         \ge c M^{1/15}-2
$$

from the chosen ancestor. Thus all fixed powers in the
inspection and comparison radii fit inside this margin.
Every other singlet and every physical support has the
larger fixed physical margin. Every earlier inspection
on this very singlet in the search is coarser than its
success. Inspections already reached during integration
are therefore at other groups. The same statements at
finer levels hold with the corresponding larger margins.

For the comparison only give all raw labels the very small
radii $\exp(-y^P)$ of Rows §3, taking $P$ large for the
polynomial supports and first-push costs, then $K>P+5$
as there. The small-radius argument uses the original
window estimate of Action §3 on the union of held links.
It does not require the improved estimate (3). Remove
the connected terms meeting two different groups when
one is released, or that group and an outside window or
inspection, including any such extracted number. The spare
cover and difference estimate apply as in Rows §3, since
the preceding distances at the relevant cut exceed its
required exclusion power of $y$. For a remaining exceptional
entry a flag inside the inspection ball is forbidden, and
one outside requires the large cover of Rows. Truncate
the regular covers at $R$ as there. The errors are at most
$C e^{-y^2}$ in variation after restoration, for each tuple.
At a new singlet success the estimate uses its own isolated
coefficient because setting all other variables to zero
leaves precisely the singleton of §2. The numerical factor
already extracted stays outside the exponential and is
linear in this label. Disjoint products with other numbers
and increments survive. Integrand (1) gives the stated
action on the same history. As in Rows the next comparison
is between the exact expressions with the previous
replacements already made.

## 4. The product after the replacements

On every surviving regular monomial at a singlet, use
Cuts (4) as an **unselected** block. Its degree and
cover are polynomially bounded by the truncation in §3.
A degree-zero term is bounded directly by its coefficient.
All projected displacements in the short part of Cuts §3
are within the indicated margins. The long tails allow
the original fixed powers of $M$. Take the spare output
cover in (3) large enough for the block price in Cuts.
Thus each such action costs at most (3) times a fixed
power of $y$, with no further volume factor.

Keep one demanded failure per level for the physical
count in Rows §4, omitting all success levels including
the finitely many new ones. The other indicators are
bounded by one in the absolute estimate. Every physical
block can still be selected because the unselected
singlet blocks are a positive physical distance away.
The extra omitted success levels cost only a fixed power
of $y$ in the descendant counts. Summing as in Rows (4)
costs $C_\eta M^\eta$ for all the remaining physical
sums. There are at most $(1+N)^{C}$ choices of the new
success levels. This is polynomial in $y$.

When $p\ge1$, each of the $p$ slots uses an action, costing
$M^{-7/4+\eta}$ by (2)–(3). Every gauge singlet contributes
a bounded number or a smaller term. When $p=0$, subtract
the product of the actual means on the **same** inspection
partition. Any remaining term has an action of weight
three or a difference (4), giving $M^{-3/2+\eta}$.
The partition with each $Y$ replaced by its mean still
uses its original prescribed positions for all inspections,
and its terminal failure estimate is again Flags (1).
Hence its sum is exactly the product of the means on the
unrestricted remaining measure. This proves (1).

## 5. Consequence on the short part

Restore the site costs and sum the placements. If $p\ge1$
the root costs of Count (2) leave at most
$C_\epsilon M^{-p/4+\epsilon}$ in variation. For $p=0$
there is at least one three-hit singlet. The error of (1)
is summable with the original absolute prices, so only
the product of its means and the other such means remains.
Each three-hit root then costs $C\beta_N^{-1/2}$ after
the position and kernel sums.

For this last estimate use a bounded number of path
slots at their prescribed widths, as in Projection §1.
The exterior Haar readings of Projection, the signed
shuffles and the constraints on which tails are short
now depend on the hit and upper positions and the scalar
entries. Restore any exclusions involving the *smaller*
gauge positions before summing those averages. Indeed,
for the restored numerical expression their cost is at
most $C_\epsilon M^{-1/4+\epsilon}$ by the same conditional
fractions as in Projection, using Rows (1) with no remaining
fine slots on the fixed smaller windows. The invariant
projection at an unexposed tree root uses exactly the same
tensor as projection on a long shared stretch. Whether
a working stretch misses the specified smaller windows
is only a validity test in the proof. The retained geometric
formulas and grid connectors make sense without that test.
For clauses where a small root had to coincide with another
one, the coincidence is a condition on the hit data alone.
The smaller gauge windows have no exposed color at a root.
Thus their indices are now unrestricted, with all numerical
factors independent of these indices. Sum them on
$\nu_A^0$ before taking absolute values.

Averages (2) and the uniform boundedness in Products §5
on the separated untouched list now cost a constant.
This last use requires the actual smooth, unmasked physical
rows of Products, including the specified current slots,
or the same uniform bound on every such remaining sublist.
At the other gauge sites and in the scalar entries the
absolute sums are bounded by Nested §2 as used in Count §4.
Consequently the short part with no residual fermion costs
at most $C\beta_N^{-1/2}+C a^{1/5}$.
This argument does not apply that inverse-coupling gain
against an unrestricted subexponential loss.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
