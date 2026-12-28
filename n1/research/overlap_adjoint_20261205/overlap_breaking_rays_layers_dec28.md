# Reducing monotone paths one coordinate at a time

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **59a83ec706e6ebdb779475e105e82b3679de1201**.

Retain the massless SU(2) adjoint Majorana half-overlap, periodic
gauge links, four antiperiodic spin axes, fixed smooth collar, zero
angle, trivial imposed center, positive exponent, fixed orientation,
all saturations and one original signed vacuum division. Use the
increasing schedule with its almost-every-coupling and zero-energy
selections. Take the cutoff limit at fixed selected period first.
Keep the assumptions of the cited estimates, including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, Proposition 118.6 and Lemma 118.7, pp. 954–955, and the
remaining hypotheses in §§118–120.

* [Rotation (1)–(5)](overlap_breaking_rays_rotation_dec28.md)
  **c81b702ec127c166124c8b09445f9807ffc71e57**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Schedule (1)–(6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Passage (1)–(3)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Source (3) and §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Networks §§1,4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Geometry §§1–2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.

## 1. An interval of layers

Use the notation of Rotation. Throughout, $a=a_N$ is the microscopic
spacing, $y=x_N$ and $\beta$ is between fixed positive multiples of
$y$. Take the marked ket $T_{I,t}$ of Passage with a fixed bounded
list $I$ of microscopic coordinates and fixed retained level $t$.
The integration measure $d\mu$ and normalization $\mathcal Z$ are
those of Passage. Fixed further microscopic stencils and first-step
windows of radius at most $C(1+y)^2$ up to the enlargements of
Networks §4 may be excluded when choosing links.

Within a coordinate slice of the common lift choose one remaining
axis. Order the bonds by the coordinate of their midpoints on it.
Use the layers of integer and half-integer values in increasing
order. Orient each path for this calculation so that its coordinate
is nondecreasing, taking its inverse on restoration if required.
The paths are monotone in all coordinates with independent signs.
Every layer interval therefore cuts out consecutive factors on
each path, including an empty factor if necessary. The order
within a single layer is always the actual path order.

Fix an interval, and use its occurring patterns and projection
$P$ from Rotation. Call a subinterval complete if every one of
these patterns occurs in it. Suppose the interval contains at
least $\lceil y^9\rceil$ disjoint complete subintervals with a
nonempty pattern set. Then we can replace its tensor of rotations
$T$ by $P$ with the following error for every fixed $p>0$,

$$
 \frac1{\mathcal Z}\left\|
     \int (T-P)\otimes T_{I,t}\,d\mu
             \right\|_{\mathrm{complement}}\le C_{p,t,d,k,I} a^p . \tag{1}
$$

The norm means variation on the complementary arguments allowed
in Passage, omitting the selected links specified below. Equivalently
test the displayed tensor entries against norm-one measurable
functionals of the output depending on the permitted complement.
There are boundedly many color entries. In particular one can put
any preceding and following rotations there, if they do not read
the selected links. Constants for the coordinate list depend on
its length and fixed window bounds, uniformly in the positions.

## 2. Selections and the conditional estimate

Set $H=\lceil y^4\rceil$ as in Source (3). Choose $\lceil y\rceil$
successive groups, each with $\lceil y^{1+1/128}\rceil$ successive
intervals. In each such interval use one complete subinterval per
distinct pattern, in a fixed order, and pick one bond of that
pattern in its designated complete subinterval. Leave at least
$\lceil 400H\rceil$ unused complete subintervals between successive
designations. The intervening layers can be included in either
neighbor. We use contiguous intervals, cutting in gaps and
retaining every unselected rotation in its original place.

At most $C_k y^{6+1/128}$ complete subintervals are needed for
these separations, since a nonempty one has at least one layer
and adjacent layer values differ by at least $1/2$ in fine units.
Skip subintervals meeting the $100H$ enlargements of the projections
of the fixed windows and original coordinates. Each forbidden
interval of length $O(H)$ can meet at most $C(1+H)$ pairwise
disjoint subintervals. Include the bounded list of periodic
images. The margin of the common lift keeps opposite ends of its
coordinate range more than $100H$ apart periodically at small
$a$. Thus the choices fit and work also on a coordinate slice.
Only the elected bonds need clearance. These choices can depend
on the original coordinates in estimating the error. The main
replacement $P$ is independent of the choices.

Hold fixed all unselected links, actual choices, the first output
and subsequent arguments as in Schedule §3. All selected links
have disjoint affected gauge factors. Use that conditional product
measure, with the full ket still in the integral. A group succeeds
if all its bonds satisfy the conditional chart restrictions. As
in Conditional, use the normalized successful laws with their
actual probabilities. The complement requirements at one choice
are independent of the other chosen links. On failure retain the
whole group, with norm at most one, and bound its indicator by the
sum of the corresponding fine flag and first noise events.

For each of the $\lceil y^{1+1/128}\rceil$ intervals of a successful
group, (2) of Rotation applies with **the same** $P$. The patterns
of this interval include the entire set and there are no others.
In particular equal signed rows give the same identical subpaths
inside every such interval. Unselected rotations in the intervening
layers preserve $P$ and its orthogonal complement by (1) of Rotation.
So do all the unaveraged interval products, with identity on $P$.
Their difference from $P$ on the whole portion is their ordered
product restricted to $1-P$.

For brevity in this computation put $m=\lceil y^{1+1/128}\rceil$
and $\lambda=1-c'_j/\beta$ from Rotation (2). In a successful
group replace interval matrices by their means in order. On the
term with the first centered difference in position $l$, keep the
preceding means and all later matrices. Apply Rotation (5) within
that interval. No other interval reads those chosen variables.
The all-mean term on the complement and the sum of the derivative
multipliers are bounded respectively by

$$
 \lambda^m\le \exp(-m c'_j/\beta)\le y^{-1/8},
 \qquad
 \frac{C'_j}{\beta}
    \sum_{\substack{1\le l\le m\\\mathrm{intervals}}}\lambda^{l-1}
              \le C'_j/c'_j .                                     \tag{2}
$$

The last inequality in the first bound uses the delay of Schedule
§3, under which fixed powers of these chart costs are less than
any fixed positive power of $y$ eventually. This use of a longer
group permits an arbitrary fixed bound on the tensor degree.
Restore the successful probabilities before discarding restrictions.

Now use (2)–(3) of Passage with the separation and group extension
proved in Source §2. More explicitly, the estimate needed here is
the mixed **derivative and event** estimate (2) of Passage. We
derive the tensor analogue of (3) here. At most one derivative
or one event per group occurs. The total number of these probes
is at most $\lceil y\rceil<y^2$, even though the number of
selected gauge bonds may exceed $y^2$. All derivatives act on
the original marked ket. A different group's mean, derivative
multiplier or failure indicator has no selected variable from
this group. In (2) a derivative of a chart argument uses the
bounded conversion into left link directions as in Schedule.
Writing $S_N$ for its flag scale, the cost per group is at most

$$
 y^{-1/8}+\frac{C'_j}{c'_j}y^{-1/16}
                + C'_j m\,e^{-S_N^{3/2}/2}
                         \le y^{-1/32}.                            \tag{3}
$$

A fixed dimension factor is harmless, including any sum over
the chart directions. For the remaining factors take the norm
of each interval operator in the tensor product, without
expanding intermediate colors. The initial bound in Passage
costs $C_{t,d,|I|} y^{|I|10^{-9}/2}$. Multiplication by
$y^{-\lceil y\rceil/32}$ absorbs every fixed power of $1/a$,
since $\log(1/a)\le C_d(1+y)$. This proves (1). No division
by a configuration-dependent scalar coefficient was used.

## 3. Decomposing all the other intervals

For a fixed layered interval with $r$ distinct patterns, take
the shortest complete initial interval, remove it and repeat
with the original set of patterns. If there are at least
$\lceil y^9\rceil$ of them, use (1) on the original interval.
Otherwise set aside the last layer of each completed interval
as a singleton. Each preceding part lacks at least one pattern,
by minimality, and the final remaining part also lacks one.
Repeat on these parts with their own pattern sets. Empty pattern
sets give identity. A single layer needs no splitting here.

With $L=\lceil y^9\rceil$, the number of resulting parts is
bounded by $(2L+2)^{r+1}$ by induction. Indeed there are fewer
than $L$ single layers and at most $L$ recursive parts. Since
$r\le3^k-1$, this is a polynomial in $y$ with fixed exponent.
For each part not already replaced, a half-integer layer has
at most one bond per path and an integer layer lies in the slice
of one lower dimension. In the latter case one can orient the
subpaths anew before repeating this argument on another axis.
In restoring the original order each independent class Haar
matrix is used on all class members, inverted on reversing a
member. Conditioning on these auxiliary matrices keeps every
other factor a contraction. Thus one never pays the tensor
dimension once per part. The layer decomposition itself is
deterministic, independent of the gauge field and of all
extra excluded positions in §2.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
