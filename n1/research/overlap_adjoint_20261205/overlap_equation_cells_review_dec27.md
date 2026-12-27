# Independent review of one microscopic force with measured rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Cells (1)–(7)](overlap_equation_cells_dec27.md)
under the stated hypotheses**, working-tree blob
**af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
I verified the 18 local pins against main
**3d8c32204ee840a776acbda52310da3ed6335503** and the two inputs
[Force](overlap_equation_probes_dec27.md)
**2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b** and
[Suffix](overlap_equation_suffix_dec27.md)
**5fa8743df1527e46395b40f01ea808a230f12692**.
The November PDF blob is
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed both inputs and contributed the extra discarded-face
tag in Force.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator. The period $d$,
output level $t$, list and positive physical widths are fixed.

## Source order and costs

With the source columns of Cells (1), subtract the combined
equation square, then the half form on $\theta+z$ from
[Block (2)](overlap_microscopic_marks_block_dec26.md).
The mark squares to zero. Skew transpose and the odd interchange
give $\theta^T C^{-1}F^T\xi=\xi^T F C^{-1}\theta$.
Thus both direct incidences have coefficient one. The kernel
minors use $\theta+r+z$ by
[Saturation §1](overlap_mixed_saturation_dec25.md).
The change to field order acts on the entire ordered coefficient.
The optional output deletions remove terms of the estimates.

The common descent cancels in each pairing by
[Blocking §3](uv20_exact_blocking.md). At the smaller side $b$
the site pairing and two ordinary sites give $a^4 b^4$ and
$a^5 b^4$. The shared births give $a^4 b^4 a(b-1)/2$
on noisy rows. All connectors read the same measured grid.
This leaves the five path types in (3) since a fixed output
column costs $C_{\epsilon,t}a^{5/2-\epsilon}$ by
[Retained (7)](overlap_joint_schedule_variation_dec26.md).
Force §2 supplies the two truncations, the fixed-slot sum
including displaced roots, and polynomial absolute cost for
the separate uses of [Passage (1)](overlap_microscopic_marks_passage_dec26.md)
at the shorter scales of [Source §2](overlap_coincident_marks_source_dec26.md).

For the remaining $m$ endpoints the counts in
[Paths §2](overlap_microscopic_marks_paths_dec26.md)
give surplus one over $1/2$ per deletion and $2l-4$
over $l/2$ per cycle of length $l$. This proves (4).
The ordinary incidence loses $1/2$, the equation incidence
$3/2$, and each output hit gains at least $3/2$.
Only $m=1,2$ require a further estimate for a direct incidence.

At $m=2$ with one equation incidence and one ordinary slot in
$\Phi$, the consumed force leaves just a bounded multiplier
after its fixed-slot cost. It contributes no coordinate or
event to the distance in Retained (1), even at coincidence.
The remaining coordinate has cap $a_t/a$. With the two-cycle
count, the power before arbitrary losses is
$$
 3/2+5/2-1/2-4+(3/2-10^{-9})=1-10^{-9}.
$$

## One equation incidence and the measured graph

At $m=1$ the per-site power is $3/2-1/2=1$. Take all collinear
run ends, the seam cuts and the corners. The grid contributes
at most $4(d/(ah))^4$ edges. Each prescribed polygon contributes
at most $C(1+\lceil a^{-1/4}\rceil)$ runs by
[Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md).
A fixed descent adds at most four per ternary digit.
Collinear subdivision adds no new positions to this list.
The exceptional endpoints therefore cost
$C_\epsilon a^{3/4-\epsilon}$ including the polynomial in $D_*$.

For a remaining endpoint $z_1$ the monotone path has a final
$D_*$-bond stretch. Every interval sharing a bond on that stretch
has transverse coordinates within $D_*$ of $z_1$. Its forward
end in the outward orientation is at least the coordinate of
$z_1$ minus $D_*$ and is farther than $10D_*$ from $z_1$.
It must therefore extend beyond $z_1$ by more than $10D_*$
on that axis. The seam cuts ensure this comparison on one lift.
A forward stretch past $z_1$ is unused by the variable path
and by all other intervals. A transverse crossing uses a
different bond.

Apply Passage (1) there with a separate exclusion list for
each expanded term. The whole variable path, all other intervals,
and both outside pieces of this interval are functions of
the allowed complement. Left and right multiplication by
those pieces preserve probability Haar for every fixed
complement. In particular the comparison is on the **full**
interval. Push to its product and the remaining measured
variables and forget the complement. This operation has norm
at most one on vector measures. All traversals are then
compositions with the same product or its inverse.

At each further replacement, tensor the comparison for the
original remaining marginal by the already removed probability
Haar factors. There are at most $D_*$ distinct intervals to
remove, so the sum of the errors still fits any prescribed
power after the polynomial costs. The last stretch of the
variable path is now free. Its single adjoint mean vanishes.
Pullback of an arbitrary bounded Borel test on $(W,A)$ along
the composition map preserves its bound. This proves the
claim without continuity of that test or independence of
the original subdivided products.

## Unconsumed mark

Force (2) loses one power in (4). Only the two ordinary
coordinates of a two-cycle need another estimate at positive
$m$. The boundary strip and the measured walks cost powers
$5-1-3=1$ and $5-1-1=3$, respectively, before arbitrary losses.
A long suffix has one unshared adjoint rotation. Two short
suffixes have one common rotation with second moment (6).
The real contraction leaves $Q_{v,z_1}^T Q_{v,z_2}$, with
the factor $1/3$ already in Suffix §1. Since
$a^5=u_0^5 b^{-5}$ the prefactor of (7) is exact.

After the color sum, [Graph §3](overlap_microscopic_marks_graph_dec26.md)
applies with one extra singlet window. Use endpoint symmetry
on the whole covariant marginal after summation, then Suffix (2)
on $A$. The same graph argument for $m=0$ leaves Suffix (1)
to pay for the discarded ordinary half form of order $a$.
Restore the common polynomial, connectors and signs after
projection. Every fixed positive power of $a$ fits the error
in (2). The subsequent ordered operators act at fixed $t$ by
[Products (12)](overlap_schedule_products_dec26.md) and
[Contacts §3](overlap_joint_schedule_contacts_dec26.md).

As finite checks I verified the centered exponential on ten
odd variables, 2,713 partitions into cycles and deletions
through $m=20$, and 331,000 interval placements with seam
distances. On the binary tetrahedral subgroup of SU(2)
I checked both adjoint moments and 13,824 assignments with
two overlapping measured products, repetitions and inversions.
These checks supplement the variation argument above.
The result concerns one linear insertion at fixed $t$.
It gives no cubic comparison or bound uniform in moving $t$.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
