# Local scalar subtractions on the measured graph at all placement distances

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **43495768715c9ecc4e1de7f54f7b07b6c87b2f46**.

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

* [Pairs (1)–(7)](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Transport §§1–4](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Frames (1)–(2)](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Rows (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Action (2)–(5)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Mixed §§1–3](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Block §§2–3](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Short (3)–(4)](overlap_cubic_short_dec28.md)
  **e44c2132bbd31df088fb26b9d04b30f0141cb7b9**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Products (6)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Networks (1)–(4)](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Schedule (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Output (1)–(6)](overlap_local_output_dec28.md)
  **ea9c8694dc398bed5c51e71ee6aa00da617b714b**.

## 1. Claim

Use the full signed coefficient $Y$ of Pairs §1, with all
the local ordinary and equation columns, the smooth separated
physical supports and no mask Raw (3). Keep the same pair
numbers $P,B$, computed **without any new observations**.
These are the two physical to elementary vacuum numbers and
the elementary equation to ordinary vacuum number, with their
actual source variables in Pairs. Add to $Y$ the observations
of Transport §1. Thus keep the graph, the allowed intervals,
links, prescribed matrix entries of additional monotone
transports, the whole centered exterior vector and the
history from the fixed level $t$ through zero. Costs are
uniform for its joint Borel tests of norm at most one, with
the specified entries of transports, as there.

One can also put into every coefficient the **same**
bounded list of prescribed centered fine coordinates and
$J$ prescribed exterior column multiplications of Rows §1.
The centered coordinates are additional external letters
in the centered word, with no new direct shifts or scalar
half forms on that list. Keep their order, including the
order in the adjoint representation of the output. Let
$b$ count the physical supports within a small fixed
positive distance of the additional centered coordinates,
as in Rows. Take $b=0$ for an empty list. Do not include
the local elementary labels of $Y$ in $b$ or $J$.

For a coefficient on a subset $I$ containing $j$ ordinary
labels of Pairs, with $M=a_0/a_N$ the cutoff ratio,
we prove for every $\epsilon>0$

$$
 \boxed{\displaystyle
    \big\|[e^{-P-B}Y]_I\big\|_{\rm TV}
     \le C_\epsilon M^{b/2-5J/2-\lceil j/2\rceil+\epsilon}.}        \tag{1}
$$

In particular Pairs (1) holds on the graph for $b=J=0$.
The error there is $C_\epsilon M^{b/2-5J/2-1+\epsilon}$
in general. On smooth deterministic elementary profiles
the local replacements of Pairs §5 are valid with the same
bounds. No conditional number given a graph outcome is used.

The essential distinction from Output is that the local
positions are integrated **together with** a physical row
if their ancestors have not separated when that row is
released. This keeps the numerical subtractions on the
same supports as their complementary coefficients.

## 2. The cost of a restricted product

Use $m_s=a_0/a_s$, $H_s=M/m_s$, $y=x_N$ and
$b_s=\lceil(\log x_s)^2\rceil$ of Rows. Fix
$r_0$ the first level with $m_{r_0}\ge\exp(y^{1/100})$.
All estimates before summation allow $C_\epsilon M^\epsilon$
for any positive loss on the fixed list.

For one label and a site at $s\ge r_0$, restrict the
label's root to the **entire** set of fine descendants of
that site. For a local label its root is the fine site
of its own stencil, including when it hits a displaced
slot. A physical root is the root used in Action. An
assigned site for every label gives a restriction of the
multilinear expression, also of each numerical pair.
Use the same restriction on the represented product of
pairs times the complementary coefficient. Summing the
restrictions on all placements gives the original expression.
No product of independent measures on the remaining labels
has been introduced.

Consider a bounded list of such sites at a **common**
level $s<N$, with at most one physical row. First integrate
to $s$ without graph or extra probes. Use $k,h,j,n=h+j$
as in Pairs to count physical, equation, ordinary and
total elementary labels of a nonempty subset. With $S_s$
the numerical exponent extracted through the arrival at
$s$, keep the other arrays $G_s$ as in Pairs. For each
array use the sum over its anchors, with any prescribed
fixed cover reserve. The following costs apply:

$$
\begin{array}{c|c}
 (k,n) & G_s\\ \hline
 (0,n),\ n>0 & M^{-n-j} m_s^{-n/2}\\
 (1,0)&m_s^{1/2}\\
 (1,n),\ n>0&M^{1-n-j}m_s^{-(n+1)/2}.
\end{array}                                                        \tag{2}
$$

Indeed use Pairs (2) with the restricted assignments.
At each $r\ge s$ a pure physical singleton still uses either
all descendants of its anchor or none. The whole signed
estimate of Action (2) applies before a joining. An
indicator of the descendant set is not differentiated.
For an elementary factor this restriction is a bounded
deterministic weight. In a mixed raw group a displaced
position is kept inside its chain cover. Restricting
that position preserves the absolute chain bound.
A connected support contains the assigned ancestors of
all its labels, so that the sum over possible anchors
at $s$ costs at most the volume of a cover neighborhood
of any one such site, absorbed as in Products (7).
One may equivalently keep the distinguished placement of
one incoming label. Higher cover weights on the last
step and these support factors cost only a subpower.

The coefficients of $S_s-P-B$ for this restricted list
cost at most $M^{-j}$ except for a pure ordinary pair, for
which use $M^{-1}$. For terms with at least three labels
and the ordinary pair, use (5) of Pairs. The count
$C_d m_r^4$ of possible anchors at each $r\ge s$ is still
an upper bound. For the other pairs, compare with the
empty output on the **same** restricted list, as follows.

A single increment with total anchor cost $d_1$ at $s$
contributes at most $C_\epsilon M^\epsilon d_1$ in
continuing to the integrated vacuum. Two increments cost
at most $C_\epsilon M^\epsilon d_1 d_2$ there. Here one
keeps only contributions using both of the two inputs.
To verify these estimates at variable $s$ use Local §2
without child counts, with per-step linear powers
$L^{-3}$ or $L^{-7/2}$ for $L=a_{r-1}/a_r$.
A scalar extraction terminates a branch. At the unique
possible joining use Products (7) with the total cost of
one input and the hit cost of the other, bounded by its
total with the indicated spare cover. There are only
$1+N$ possible steps, their scale polynomials cost
$C_\epsilon M^\epsilon$ and the interval products are
those of Pairs §3. At $t$ use the ordinary finite output
bound and continue the remaining draws. This argument
needs no smallness of the unscaled $d_i$. It is the
fixed-degree version of Flags (5).

Consequently the difference between $S_s$ on a pair
and the full vacuum number costs the pair entry of (2)
plus the product of the singleton entries. For one
physical and one elementary label the cost is bounded by

$$
 M^{-j}m_s^{-1}+m_s^{1/2}M^{-1-j}m_s^{-1/2}
                   \le 2 M^{-j}m_s^{-1}.                          \tag{3}
$$

For two elementary labels the cost is at most
$2M^{-2-j}m_s^{-1}$. The actual number is zero
on two equations. This proves the assertion for
$S_s-P-B$. These comparisons use the unrestricted
vacuum to calculate a numerical coefficient before any
inspection. They are valid for every deterministic
assignment of the sites.

At $s=N$ use the raw inputs of Pairs §3 with the
truncations of Rows §2 for the physical kernels.
They obey (2) since $m_s=M$. In estimating the
subtracted numbers themselves there, the first push
of one or two specified inputs and the same continuation
argument give (3) with an arbitrary loss. The grouped
raw terms with fewer free positions have the same
powers. For instance a direct shift of an equation
has price $M^{-1}$, while a direct ordinary shift has
price $M^{-2}$. Bounded gauge multipliers on the
terminal word use their value bounds. A truncated
force uses the polynomial bound of Rows §2.

## 3. One search for the entire tuple

First apply Transport §§2–4 and Frames to reduce to the
short windows. The fixed stencils of elementary labels
are parts of their gauge singlets, also in each
component rotation. At this stage one can expand every
position and every number, keeping the stencils among
the excluded sites on the working bonds. The errors of
these reductions allow any fixed power of $M$. Indeed
the number of choices is polynomial in $M$, and the
vacuum numbers at fixed positions have at most polynomial
cost by §2. As in Output §2 the short geometry is
determined by the observed arguments independently of
these local labels. Keep the actual Borel windows
and all prescribed coordinates and columns as fixed
windows. The powers on the number, diameter and covers
of these windows are fixed in advance.

Use the small radius $\exp(-y^P)$ of Rows §3 in
comparisons only, writing $P$ as an exponent here
separately from the pair polynomial. Choose it as
there for the original windows and fixed list.
Use an inspection radius $R=\lceil y^K\rceil$ with
$K$ as in Rows. Choose a polynomial distance $D_1$
larger than required for that comparison, its ball
sizes, the long displacement test of Cuts §3 and the
window bounds. Choose $D$ larger still, with
$D>10(1+p)D_1$ for the total number $p$ of
external labels under consideration. All distances
at a level are periodic maximum distances in its units.

For each tuple of original roots perform the following
partition in increasing levels, starting at $r_0$.
The choices depend only on sites and the actual flags,
not on which positions will be used in a numerical pair.
Keep all the sites, including dummy sites used by those
pairs.

1. At $s<N$ join active ancestors at distances at most
   $D_1$ and take connected components. A component
   is eligible if every member is farther than $D$
   from every window ancestor. A component has
   diameter at most $pD_1$. Thus it has at most one
   physical support for large $N$.
2. When there are eligible components inspect **one union**
   of the radius $R$ balls about all their sites.
   On a failure keep all active labels for descent.
   On success release all the eligible components
   at their present sites. Only the others descend.
   With no eligible components there is no inspection.
3. Stop at $N$ with the remaining sites, using the
   components for the distance $D_1$ there and no
   inspection. Call these the terminal components.

Each decision is the exact split $1=(1-F_s)+F_s$ of
Flags at the indicated union, applied only on branches
needing that decision. For fixed outcomes, the sites of
release and the terminal sites determine the previously
tested ancestry. Each released site contributes **every**
descendant choice independently for its own label. Later
decisions do not examine released labels. In particular
the indicators are common functions on the history for
this entire product of descendant sets. One may use the
same partition on the monomials of $e^{-P-B}Y$.

Here is the count at fixed inspection and release levels.
At $r_0$ there are at most $(C_d m_{r_0}^4)^p$ tuples.
If there is no eligible component, every active site
lies within $D+pD_1$ of some window. Hence at the
**first** subsequent inspection, or at $N$ if earlier,
the number of possible sites for all active labels is
bounded by a fixed polynomial in $y$, by counting the
last parents and their children as in Rows (2).
This bound also applies just after a success to the
remaining sites, which were all ineligible. A failure
can cost at most $L_{s+1}^{4p}$ choices for descent.
At least one eligible site persists after a failure:
its children are farther than $D+pD_1$ from every
window ancestor by the centered block inequality.
So the next level is inspected unless it is terminal.
There are at most $p$ successes and at most $p+1$
runs of consecutive failures. Thus the pattern of levels
costs a fixed power of $1+N$. With $\mathcal S$ the
sum of $S_s^{3/2}$ over the failure levels in Flags,
the tuple count for one pattern is bounded by

$$
          C_\epsilon M^\epsilon e^{\mathcal S}.                   \tag{4}
$$

Indeed $L_{s+1}^{4p}\le e^{S_s^{3/2}}$ eventually on
this range by Schedule. The powers on $D,D_1$ enter the
count here but do not increase the number or size of
the observed windows or the number of inspected balls.


## 4. Numbers across components

Fix the recorded tuple, including all its inspections.
Use a different restricted pair number for each pair of
labels, by summing its actual fine positions through
the descendant sets of this tuple. The factors not
in that pair do not use those fine positions. This use
of multilinearity applies coefficient by coefficient to
the scalar exponential. Split it into pairs internal to
a component at release or termination and pairs crossing
between such components. In the crossing factor fix a
matching. Take out its numerical coefficient, removing
its labels from the remaining input. Keep the sites
and tests of all removed labels in the partition.

For a crossing pair let $s\le s'$ be its two levels.
At $s$ the two ancestors have distance greater than
$D_1$. Through $s$ the connected terms joining them,
including every newly extracted number on the pair,
cost at most $C e^{-y^2}$. Indeed the distances persist
to finer levels up to bounded ancestor errors. At a
joining the cover has at least $cD_1/b_N$ balls, also
for a direct shift by its connected chain. The total
sum before spending that spare cover costs at most
a fixed power of $M$ by Pairs §3, even by expanding
the two positions individually. The continuation
argument of §2 preserves the error. A crossing $B$
entry is zero by disjoint sites.

For a remaining physical to elementary number there
are two singleton inputs. At their own levels use
the full descendants estimate (2). Bring the finer
one to $s$ by the total-root estimate in §2. No
physical singleton restricted to a **proper** part
of its descendants is given the signed bound at the
coarser level. With $m_U,m_v$ the respective ratios
at the two assigned sites, before this transport
the product costs

$$
                 m_U^{1/2}M^{-1-j}m_v^{-1/2}
                       \le M^{-1/2-j}.                            \tag{5}
$$

The continuation to the vacuum costs only a subpower.
For an equation label one could use the stronger direct
chain bound alone. Thus all crossing charges are paid,
including one power per ordinary label. No absolute
microscopic estimate in the two root sums was needed
for (5).

## 5. Simultaneous replacements on the success levels

Use Rows §3 from fine to coarse, with the following
explicit form of the replacement at a released component.
Suppress all its remaining labels. At $s$ insert on the
resulting ket the coefficient of the exponential of
its **pure regular increments**, evaluated by the actual
projected action of Integrand, multiplied by
$\exp(S_s-P-B)$ internal to this component. Here the
subtractions use precisely the restricted pairs of §2.
Keep all the terms on the other components, the graph
and the inspection indicators. In the action retain only
covers through $R$ balls. The error is $C e^{-y^2}$ in
variation **after** integration down to $t$ per tuple.

For clarity, the comparison has the following properties.

* The comparison is on the labeled expression before
  absolute values. At an actual signed replacement any
  connected contribution at or above the cut from this
  component meeting a remaining raw group, an earlier
  replacement, a window or an inspection already made
  during integration requires a cover of at least
  $cD_1/b_N$ balls. For a window use eligibility.
  Another active component has distance greater than
  $D_1$ at the cut. Previously replaced components
  were still active at this cut in the coarse-to-fine
  search. Their ancestors, also those of any finer
  inspection balls, are outside the same component.
  Balls and previously truncated actions enlarge their
  assigned positions by much less than $D_1$.
  On the level of this success retain its one clean
  test. All strictly coarser inspections act after
  the replacement. This proves the distance assertion
  with a fixed fraction of $D_1$. It applies also
  to connected numbers at their extraction.
* Use small radii as in Rows §3 for this comparison.
  There are only the fixed number of new source labels,
  their complete fine sums costing at most a fixed power
  of $M$ before that reduction of radii. The startup
  proof of Action §3 and Pairs §§2–3 applies with the
  extra measured windows. For simultaneous adjoints and
  centered letters keep the two ordered raw sublists
  of [the Pairs review](local_pairs_review_dec28.md)
  **a9b8ca847e508fd7128bd1592a77267e1797f3ac**, §1, just as in Action §3, item 3. An occurrence of
  an elementary label inside a displaced direct hit
  still has its site attached to the chain. Joining
  such a hit across two components therefore obeys
  the same deletion bound at startup. A scalar
  gauge pair of Raw (1) has its two labels on one site.
  Independent numerical subtractions multiply outside
  the connected comparisons.
* The expansions at a clean test use Flags (3) on the
  union. An exceptional entry of the component with
  a flag inside the union is forbidden. An assigned
  flag outside it has cover at least $c R/b_N$ to
  an actual assigned site of the component. The same
  spare cover bound handles the omitted long regular
  entries. For a disconnected product make the deletion
  only on the offending factor. Removed mixed terms,
  including mixed numbers, thus cost at most
  $C y^C(e^{-cD_1/b_N}+e^{-cR/b_N})$ at the small
  radii. Flags (2) for differences, followed by
  restoration of the radii as in Rows §3, gives the
  claimed error. The bound on the number of balls in
  each union is the fixed label count. If needed for
  this comparison, expand a demanded union failure as
  one minus its clean test at a cost of at most $2^N$.
* Upon suppressing the other sources, the surviving
  increments are exactly those from the restricted
  inputs of §2. The pure contribution in the regular
  exponential can contain several entries with
  disjoint sets of labels and all their internal
  contractions. Remove its whole exponential, to
  the given coefficient order, and act with that
  projected polynomial on the ket by Integrand (1).
  This also follows by extracting one disjoint
  partition at a time, since products of projected
  excitations have zero mutual anticommutators.
  This uses the source and operator signs of Pairs
  §2. The even numerical factors commute with the
  extraction. In comparing at the next level keep
  these inserted terms with their actual supports
  and small radii as in Rows. In particular terms
  from one coefficient with several supports may
  be kept as their separate entries in the product.
  No new cover joining them for free is used.
  Compare exact histories differing by this
  replacement only and telescope as in Rows §3.

A terminal component uses the bounded final lists at
$N$, with their original order, and the corresponding
restricted internal numerical subtraction. All discarded
chain and face tails in using Rows §2 admit a fixed
power of $M$ for all other factors, including the
unexpanded numerical subtractions. One may do the
terminal truncations on the terminal branch alone.
The regular success estimates use the untruncated
signed singletons.

## 6. The absolute integral and the odd components

Reassemble the actual measured functions before
variation as in Frames. In the absolute integral
keep every failure in (4) and discard the clean
indicators. Apply Cuts (1), (4), with the following
separation checks for projected monomials.

At different success levels the displacements of
Cuts §3 and the interlevel substitution of Networks
§3 are within the margin $D_1$ at the coarser level.
This is also the separation from a terminal site.
Consequently the short reordering gives no cross
contraction between these levels. The same argument
at equal levels works on different components.
Within one component at a level one may have
several overlapping regular monomials. Use the
within-block reduction of Cuts §3 on the concatenated
list at that level, resolving equal canonical
coordinates with at most $2^k$ terms for $k$ letters.
Keep the original individual covers for the surviving
coordinates. Cuts (1) permits overlapping unselected
blocks, and deletion only saves slot weights. Thus
the cost uses the sum of the original cover sizes,
without paying for the distance between two
disconnected entries. The projected displacement
tail proof of Cuts §3 uses polynomial bounds on
the total degree and on these covers, unchanged
here. The stronger output reserves of (2) pay the
monomial costs of Cuts (4). Terminal microscopic
adjoints from the elementary multiplications are at
the extreme left before the intermediate actions.
They can leave as assigned columns. For them it
suffices to discard their additional column gain.
The prescribed $J$ columns keep the full factor
$M^{-5J/2}$ with an arbitrary loss.

Retain the elementary powers of (2) and §2 on every
partition block. An ordinary pair in the numerical
exponent is the only exception to a full inverse
power per ordinary label. A nonscalar block with
only elementary labels pays, in addition to
$M^{-j}$, at least $M^{-1}$ by (2). The term
“nonscalar” here means a marked increment left
after numerical extraction, also when it has
degree zero in the exterior variables. Each block
involving one physical and at least one elementary
label costs at most $M^{-j}$. Crossing pairs have
already been paid by (5). A physical singleton costs
$m_s^{1/2}$ and is odd, including at a terminal site.

Select every such singleton at a fixed physical
distance from the additional centered coordinates
and the remaining unselected blocks. Use a testing
distance smaller than a tenth of the physical
support margin, decreased if needed for the given
definition of $b$. All components with a physical
label are within a vanishing physical distance of
its support, also at coarse success levels since
$m_{r_0}$ dominates every fixed power of $y$.
Thus each selected singleton gains
$(m_{r_0}/m_s)^{7/5}$, with net cost bounded by
$m_{r_0}^{1/2}$, a subpower. For a singleton near
a prescribed centered coordinate use $M^{1/2}$
within the budget $M^{b/2}$. Every remaining
unselected physical singleton must be near a
nonscalar block of **only** elementary labels.
Indeed a block containing a different physical
label lies near a different separated support.
Charge the $M^{1/2}$ to the extra $M^{-1}$ on
one such elementary block. No block can be charged
twice. Numerical coefficients require no distance
and do not obstruct selection.

These are the only uses of fixed physical separation
in the projected estimates beyond the support count.
The proof of Cuts (4) uses physical separation for
the selected charges in Cuts (1). For the ordering
of the other blocks the displacement margin proved
above suffices. No separation among unselected
coordinates in the positive integrals is needed.

Finally the inspection cost is $e^{-2\mathcal S}$.
There is no chosen success on a failure level, so
it pays the entire count (4). All large-displacement
and comparison errors remain negligible even on
summing every original position. A partition of $j$
ordinary labels uses at most $\lfloor j/2\rfloor$
exceptional ordinary pairs. This proves (1). For
the two conclusions in §1 restore $e^B$ or the local
Taylor choices exactly as in Pairs §§4–5, after
summing the search, on the **full** deterministic
profiles.

In particular (1) controls centered insertions,
isolated hits and output multiplications in one
specific scalar prescription. It gives no vanishing
claim for the equation-only coefficient, no
unsubtracted limit and no period-uniform estimate.
A transported elementary label with a free starting
site is not a prescribed matrix entry in this proof.
No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
