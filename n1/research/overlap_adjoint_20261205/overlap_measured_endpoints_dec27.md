# Counting the ends of measured adjoint paths in a microscopic Ward coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the inputs of Networks and Table, at fixed output level and period. The comparison below is on the original path products with one microscopic insertion. All colors on the measured arguments may be kept.

* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Trunk](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Profiles](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Grid](overlap_division_graphs_dec25.md)
  **aa92b448538733531227348424686c86db543746**.
* [Means](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Rays](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Odd](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Contacts](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Adjoint](overlap_mixed_local_dec25.md)
  **ee580bd14008d212d859b2cb245fc6e5402b19e1**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.

## 1. The test on positions

Use $a=a_N$, $M=a_0/a$, $y=x_N$,
$D_*=\lceil y^6\rceil$, $M_0=\lceil a^{-1/4}\rceil$
and the periodic lattice distance in the maximum
metric, in fine units. The fixed measured graph
$W$ is as in Networks. Besides that graph allow
specified walks with at most $C(1+y)^C(1+M_0)$
straight runs altogether, with repeated uses
and reversals. Allow also that many specified
sites and individual links. Bounds are for
arbitrary joint tests of these fixed products
and of the retained output, invariant in the
latter arguments as in Networks §1. Include
every read end in the fixed list, in particular
the two ends of a product of length zero.
All choices of fixed positions in this proof
are before the variable endpoints are summed.
They may subsequently be integrated with their
original weights.

Use a fixed number $m$ of additional elementary
paths. Label $i$ has site $z_i$ with transport back
to $o_i$ as in Schedule §1. Use any of

* the actual nested widths, including one site,
* the four or six runs of Means §1 at fixed
  positive widths,
* the signed ray of Rays §2 in the prescribed
  common lift.

At fixed type and width the site specifies the
whole path, with one root, or a fixed finite
choice resolved first. The lifts have spans at
most half a period. A path has at most
$C(1+y)$ straight runs for the grids and
$4M_0$ for a ray. Keep as ends the root,
all run ends, including turns, and the terminal
site. The path is used once, in the adjoint,
with exactly one open root index and the
other index paired with the actual terminal
slot. These are the terms of Cells (1) and
Hits (5) after separating the elementary
pair exponentials. An endpoint can supply
an original centered coordinate, a direct
hit of a letter of the physical insertion,
or an output multiplication. Scalar pairings
are in the **fixed** list after fixing their
positions. The unpaired variable paths are
not otherwise read. Deterministic spin and
profile factors can depend on all positions.

Keep the physical rows of Networks §1.
On terms with direct hits keep their original
coefficients summed over the allowed roots.
Use complete color contractions at the
terminal sites, including the transposed
charge pairings. In particular the combined
row is gauge invariant before the elementary
slots, and only the roots carry the extra
color transformation after inserting the
transports. This condition also permits
a bounded number of additional covariant
microscopic slots at sites on the fixed list.
An additional invariant stencil is read via
the fixed products or individual links, or
counts as one of a bounded number of
$C(1+y^2)$ windows with specified centers
on the fixed list.

For each $i$ require one of the following.

1. Its site $z_i$ lies within $10D_*$ of a
   fixed end or prescribed site.
2. There is a $j\ne i$ such that $z_i$ lies
   within $10D_*$ of an end of path $j$.

The root $o_i$ of that **same** path does
not count. Terms not meeting this test on
every path have total contribution at most
$C_P a^P$ for each fixed $P>0$ in the
specified projected variation. This remains
true after any fixed polynomial cost in $M$
from site sums, weights or additional
operations with the same measurement rule.

## 2. Removing an interior crossing

The truncations in Force §2 and Hits §2 have
the stated accuracy, also after any such
polynomial costs. Keep the covariant blocks
intact, including the two linear contributions
to the gauge equation. Suppose $i$ has neither
witness in §1. At length below $D_*$ its
root is then distinct from all other roots
and fixed ends. Rotate there with probability
Haar. At internal vertices a rotation cancels,
including on a closed passage through the root.
At an elementary terminal slot the rotation
cancels with its tensor by covariance of the
occupied coordinates, the direct contraction
or the substitution column. The induced
action at the output leaves its reading
unchanged. Only a single root adjoint remains,
whose average is zero. This also applies to a
zero displacement. Use the original contracted
tensors at this step, before taking any
absolute coefficient bounds.

Otherwise keep the last $D_*$ bonds of path
$i$ in its outward order. Split **the other
walks together** at all collinear ends, keeping
a product per interval, with all uses of one
interval identified. This includes fixed and
variable walks. Endpoints for this splitting
are the original run ends. One can split on
the circle of a periodic line. When a chart
cut is needed on a line meeting the last
$D_*$ bonds, place it at least a quarter
period from the coordinate of $z_i$. No
transverse crossing requires a split.

Consider an interval sharing a bond in the last
$D_*$, and orient it as that bond is traversed
outwards on path $i$. The transverse coordinates
are within $D_*$ of $z_i$. The forward end of
the interval is more than $10D_*$ from $z_i$
in the maximum metric. On the lift starting
at the shared bond the interval must therefore
continue at least $D_*$ steps **beyond** the
axial coordinate of $z_i$. The first $D_*$
bonds past that coordinate are wholly unused
by $i$, by monotonicity and the half-period
bound on its span. This holds separately for
either sign of this axis. No other split
interval contains any of these bonds.

For this comparison alone expand the physical
row at individual roots. Use Passage (1)
with the length and separation of Source §2.
At each term exclude its bounded number of
$C(1+y^2)$ windows and fixed microscopic
coordinates. For output hits keep the
first-step windows and subsequent data of
Retained §5 as in Networks §4. This is done
even for windows situated at $z_i$. The
separations of size $\lceil y^4\rceil$ and
the exclusions fit the stretch by Source §2.
All other measured links used in the test
are outside the selected bonds. Thus replace
the **whole** through interval by probability
Haar, retaining the original marginal on the
other intervals and on path $i$. All uses
of this same interval read the same new
variable or its inverse. This last assertion
follows by multiplying Haar on both sides by
the unselected products at fixed complementary
data, then forgetting those factors.

Do this on every interval sharing one of
the last $D_*$ bonds, at most $D_*$ times.
In every step it is the original marginal
on the remaining variables to which Passage
applies. Now the last $D_*$ bonds of $i$
are free, with just the same allowance for
the microscopic windows. Apply Source §2
on this monotone path. The one adjoint
entry has zero Haar integral. The number of
terms, individual absolute costs, errors
from the truncations and number of changes
of variables are covered by taking a larger
power first. This proves §1. In particular
an incidence with a physical slot at $z_i$
does not count as a fixed end preventing
the argument.

## 3. Cost of a list

Allow weight $C a^{5/2}$ per site for now.
Use $q=1/4$ for the allowed run count, or
$q=0$ if the total number of fixed and
variable runs, individual links, specified
sites and exposed ends including those of
zero-length products is polynomial in $1+y$
after the permitted removals. The following bounds
permit a common factor $C(1+y)^C$.

At each label record a fixed witness or draw
one arrow to a witnessing different path.
Choose just its label, postponing the choice
of the precise end. There are at most $(1+m)^m$
systems. At a fixed target, the source of
the arrow has at most
$C(1+y)^C a^{-q}$ sites. The same bound holds
for a fixed witness. Indeed there are that
many ends before the factor $C D_*^4$ for
each neighborhood, which only increases
the polynomial. Delete vertices with no
incoming arrows successively and sum over
their sites first. Each gives exponent
$5/2-q$. The remaining components are
directed cycles of lengths $l\ge2$. Delete
one arrow per cycle. Sum its source freely
at the end, at cost $(d/a)^4$ sites. The
other $l-1$ arrows give the preceding count.
The exponent per cycle is therefore
$$
 \frac{5l}2-4-(l-1)q
    =l\left(\frac12-\frac q2\right)
                         +(l-2)\left(2-\frac q2\right).             \tag{1}
$$
A deleted vertex contributes
$1/2-q/2+(2-q/2)$. At odd $m$ there is
at least one such vertex or an odd cycle.
Thus for the complete list the site weights
on this set sum to at most
$$
 \boxed{\displaystyle
 C(1+y)^C
 a^{\,m(1/2-q/2)+(2-q/2)\mathbf1_{\{m\ {\rm odd}\}}}.}              \tag{2}
$$
In particular with rays the exponents for
$m=1,2,3,4$ are at least $9/4,3/4,3,3/2$.
At $m=2$ with two deletions they are at
least $9/2$. In a two-cycle one may first
restrict either endpoint to a set of fraction
$\lambda$ of the volume, improving its bound
by this factor, by dropping the arrow from
that endpoint. Neither (1) nor (2) uses a
common coordinate order on the different
paths.

In the absence of variable rays and fixed
rays, with the other additions of Networks,
one can first remove the nonaxial fixed
representatives as in Networks §4. Their
Haar variables are independent and the
other data keep the original marginal to
every requested power. The site rotation
in §2 now concerns just that marginal.
Run the witness test anew on these remaining
walks, with none of the removed tick ends.
The count concerns this reduced set.
Thus $q=0$ is available even with the
specified fixed polygon observations.

For the usual site powers replace an
ordinary factor by an equation factor
at cost $a^{-1}$. Add $5/2-\epsilon$ to
the exponent per output hit when the
column bound is available. For instance
this is so by Retained (7) on the absolute
integral, or by Networks (1) on the graph
allowed there. No column norm has been
pulled outside a signed estimate.

## 4. Fixed counting budgets

Here is a second use of the count, with
no variable rays, under the conditions of
the preceding $q=0$ case. Suppose all
$m$ weights have the form
$\sqrt a\,|w_{h,X}| h^{-2}$ of Profiles (2),
where $h$ is the width in bonds, $X$ its
root, and the sum of $|w_{h,X}|^2$ over
widths and roots is at most one per label.
The extra fixed-width grid rows also have
this form up to constants depending on
their fixed data. Restrict the test on
positions also by requiring every root
appearing once to belong to the fixed list
of exposed sites or ends. Other terms are
zero by the same root rotation as in §2
without the length restriction. Then
the weighted bound in (2) can be replaced
by
$$
                         C(1+y)^C a^{m/2}.                        \tag{3}
$$
Indeed first choose the widths, with only
$C(1+y)$ choices per label, and fix the roots.
Keep the factors $h^{-2}$ in the counts.
In a cycle delete the arrow **from a vertex
of smallest width**. Its unrestricted site
count is at most that width to the fourth
power, paid by its own $h^{-2}$ and any
other one on that cycle. For every deletion
the polynomial count is sufficient. The
result is uniform in the roots. Partition
the labels by equality of roots. On a class
of size at least two sum the product of
absolute weights by counting Cauchy–Schwarz
on two and the unit supremum bound on the
rest. On a singleton sum on the polynomial
fixed list by the same inequality. The
number of partitions depends only on $m$.
This gives (3). It does not supply the
odd-count improvement of (2) at shrinking
widths.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
