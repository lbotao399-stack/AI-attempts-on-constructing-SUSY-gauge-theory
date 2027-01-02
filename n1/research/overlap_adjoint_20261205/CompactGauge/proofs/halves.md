# Reflection through the actual insertions

## Conditional independence of two interiors

Use the [cut comparison](cut.md) on the interacting
product and the [physical insertion](comparison.md)
with its original coefficients on that comparison.
On the coarsest retained grid of spacing $a_s$
choose a link plane $p=(k+1/2)a_s$ and its opposite
$p+D_0/2$. When the profiles use the whole hierarchy
take $s=0$. All finer grids have both planes since
their ratios are odd and their side counts even.
The children $Lv+r$ of parent $v$ on the normal
coordinate map to $L(2p/a_s-v)-r$ on the next mesh.
Use the centered **auxiliary** cell here. No
equivariance of an individual physical corner path
under that reflection is assumed.

Include the two endpoints of each link, every tag
and its stencil, and the coefficient arguments of
all inserted rows. Require each level-$l$ read to
lie in its designated open half at distance at least
$8 b_l a_l$ from both planes. The [instruction law
and repair](frame.md) have finite ranges at their
specified index and ratios. Include both independence
ranges, possible branches of the predictor, the raw
tree and clip, all $J_{l+1}-1$ spatial averages and
all four endpoint directions in an enlargement by
at most $b_l$ child units by delay. Then

$$
           8 L_{l+1} b_l-b_l\ge8 b_{l+1}+2
$$

since $b_{l+1}\le2b_l$ and $L_{l+1}\ge3$.
The profile start at $t$ fits this margin eventually
on any compact interior support by [the actual
pullback radius](collisions.md). The numerical Taylor
terms require no additional gauge arguments.
This condition concerns the exact sampling kernels.
It would be false for unrestricted analytic
expansions of a reference band projection.

The conditional sampler commutes with the reflection.
In [November §7.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf) the rooted
objective and all eligible axial order choices are
permuted with their multiplicities. The unique
regular minimizer follows those permutations.
Centered weights on a bond in direction $\mu$
satisfy $w(x+L e_\mu-L(v+e_\mu))=w(x-Lv)$.
For reversal use the inverse of the **same** sampled
outcome. All uses of a site frame and internal tree
order agree. The repair cells and marks transform
under the simultaneous relabeling in the instruction
law. In the clip on reversing $v,u$ the relative
element $v u^{-1}$ becomes
$v^{-1}u=u^{-1}(v u^{-1})^{-1}u$.
The cutoff logarithm is therefore the negative
conjugate and this also interchanges the stopped
branches. Ordered path averages, real spin-blind
columns and the scalar wave intertwine the reflected
action, including the lifted seams. These checks
apply after trivializing the correction on a common
patch, and on its overlaps by the relift identity.

At fixed finer links integrate every unused bond
likelihood to one and restrict all site choices
to the two enlarged interiors. Their laws factor
across these sets, including the finite cyclic
instruction laws. In fact even the restriction to a
whole interior is unchanged if the temporal twist
is removed. A cyclic displacement with nonzero
normal coordinate has a missing letter in either
unused margin, since its step is below the buffer.
Every retained run has the same lifted neighbors
before and after changing the gluing. Its law
is the deletion law on those paths, independent
of the completion beyond the gaps. The cycles
with zero normal displacement are unchanged on
the spatial sheets. The independent orientation
marks have the same property. This verifies the
comparison also on a family filling the transverse
slab, without assuming a global lift to one patch.
Within each interior use a single
realization on intersections. This proves inductively
for the conditional pullback $\mathcal D$ to the
microscopic links and centered operators that

$$
       \mathcal D((\Theta F)G)
                      =(\Theta\mathcal D F)\mathcal D G .
$$

The equality uses the reflected interior data for
the first factor. At nontrivial temporal twist the
interiors use the same spatial data in [the seam
representative](cut.md). The twist appears on the
boundary pairing. The pullback preserves each
singlet. These statements precede integration over
the shared microscopic links.

## Signs on ordered sets and their counterterms

Use $S=C\gamma_4$ in the normal time frame. A real
clover component in plane $\rho\sigma$ has multiplier
$\epsilon_\rho\epsilon_\sigma$ with $\epsilon_4=-1$,
the other signs one. Its four leaves permute with
reversed orientation exactly on planes containing
the normal. A covariant difference receives its
axis sign. For $k$ ordered fermions the physical
antilinear label map $R$ uses reversal within the
field, with factor

$$
 (-1)^{k(k-1)/2}=i^{\,k-(k\bmod2)} .
$$

Conjugate coefficients and spin profiles once.
Thus the odd current orientation uses
$\epsilon_\rho\epsilon_\sigma S$ and the ordered
pair uses $-\bigwedge^2 S$. For a field-order
expression in the centered Berezin letters the
single-source operator representative has the
same factor $i^{k-(k\bmod2)}$ on its $X_{\rm op}$
coordinates. In particular the field-order pair
is represented by $-X_1 X_2$. Do the conversion
on each constituent type before adding terms.

The operator reflection acts on the raw one-letter
coefficient by $i S$. The clover differential
has the same plane sign as the clover. The
constant spin readings exchange the two Weyl
spaces and the two-slot tests take their alternating
product. This works also on the radial test spaces
of [the physical lifts](marks.md), since reflection
pulls back homogeneous forms, their derivatives
and the entire signed stencil. Choose the signed
averages of all placement identities **on each
map before substitution**, including additive
mask changes and their negative terms. Keep each
label identity when reordering the exterior
variables. The incident-parent shares commute
with reflection. Thus the full signed projection
onto each reading intertwines the actions, as do
its triangular lifts by uniqueness of the solve.
For an initial finite-dimensional right inverse
average the conjugate maps first, preserving the
right inverse since the projection is equivariant.
The ordered inverse products of [the columns](columns.md)
then commute by multiplication in their original
order. The filters at the two chiral charges are
exchanged, also when the two residues agree.

For a list $I$ write $b_I$ for the number of odd
labels and $H_I$ for its operator coefficient with
the exterior sources taken to the left. Let $RI$
act without reversing the list yet. Then

$$
 \Theta_p H_I=i^{b_I}H_{RI},\qquad
 A_I=i^{b_I}(-1)^{b_I(b_I-1)/2}H_I=i^{b_I\bmod2}H_I,\qquad
 A_{\Theta I}=i^{b_I\bmod2}\Theta_p A_I.
$$

On singletons use the order conversion above.
On multiplication the Grassmann signs are real
and the exponents add. The two ordered complementary
contractions in [the assigned comparisons](frame.md)
are exchanged by the swap of band and complement
with order preserved. The same follows by applying
$\Theta_p$ to their defining exterior substitution
and using the real commuting column. Canonical
reduction, integration, identity extraction and
flag restoration therefore preserve the first
formula. In [the collision recursion](collisions.md)
the even projection, its complement and each
step of the reverse lift carry that same phase
by induction on subsets. In particular the initial
pair from two odd labels carries $i^2$ throughout.
The central child reflects to the central child,
and the Taylor terms have total-order cutoff with
the same orthogonal transformation on displacements
and derivatives. They too carry the phase of their
entire label set. The list reversal supplies
$(-1)^{b_I(b_I-1)/2}$ for the last equality.

No starting diagonal or scalar subtraction joins
two strict separated halves. For lists $I,J$ in
the two halves this gives
$H_{I,J}=(-1)^{b_I b_J}H_I H_J$ and $A_{I,J}=A_I A_J$.
Extra centered rows have their own ordered odd
variables. This proves the cut inequality on the
full coefficient including coincidences inside
each half, for all four normal axes.

On a fixed list of such buffered observations in
the untwisted reference, the comparison is positive
after its own division. For a finite vector of
coefficients $c_i$ the physical quadratic form at
the moving start is bounded below by

$$
 -2^{-N/4} e^{C A_t}
       \left(\sum_{\substack{i\\\mathrm{half\ words}}}|c_i|\right)^2
$$

by [the comparison estimate](comparison.md).
Changing the unaccompanied profile start back
to $N$ adds the corresponding error in
[the two-start calculation](profiles.md). This
is a fixed-period assertion about these auxiliary
and local words. A statement for the normalized
sum of global sectors uses the folded cut and the
separate central law.
