# What the fitted array has to span

In [Schedule generation, Theorems 1 and 2](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#1-statement) the generators carry a dimension and the exterior words are arbitrary. The [separated-word argument](../target_generation_words_20270102/PROOF.md) uses a graded family whose derivatives span modulo the kernel of all separated insertions. This note proves a criterion for that hypothesis and transfers the simultaneous estimate to the same array. The criterion can be used before any conclusion about the Hilbert space.

## The kernel and the undifferentiated columns

Write $W'$ for the selected projected words, $I$ for the vectors annihilated in a single slot against **all** separated exterior labels and compact tests, and $J(A)$ for the invariant span obtained by applying the four selected differential actions to the offered labels $A$. The [single-insertion linearity](TargetGenerationSeeds/Null.lean) makes $I$ a complex subspace. Moving one derivative to the test preserves separation since the test support shrinks. Thus $I$ is invariant, as is $J(A)+I$.

Let $b(x)=\pi\iota(\mathrm{code}([],x))$ be the empty-path seed. By [coverage_iff](TargetGenerationSeeds/Coverage.lean) it is necessary and sufficient that $b(x)\in J(A)+I$ for every bare polynomial $x$.

1. Necessity follows by testing these vectors. For sufficiency, append one difference direction to a path. The [difference identity](TargetGenerationSeeds/Differentiate.lean) puts the resulting label in the invariant span modulo $I$. The proof compares the difference and the quotient action as insertions against arbitrary spectators. Changing any chosen representative in that comparison is harmless by the original reference equality and differentiated test identity.
2. [The coded components](TargetGenerationSeeds/Packed.lean) are finite for each bare polynomial. They reconstruct its fitted values on the actual grids. A difference with zero fitted values belongs to $I$ by passing the slot equality through the two original limits. Finally the original target terms admit reference replacements and the quotient map is onto.
3. Ordered products of [letters](TargetGenerationSeeds/Monomials.lean) span the bare algebra, including the empty product. For the original projection $P$ let $x_l$ be such a product and $e_l=(1-P)x_l$. Then $Pe_l=0$ by idempotence and $1-P$ fixes $\ker P$. Applying $1-P$ to the spanning identity proves [the complementary span](TargetGenerationSeeds/Complement.lean). The remaining range is the reference range. Its images agree with the twenty-six projected targets modulo $I$ by [ref_null](TargetGenerationSeeds/Centered.lean). Thus one needs just those targets and $b(e_l)$.
4. A complementary column that vanishes eventually in the outer index and then eventually in the inner index vanishes on the selected indices by strict monotonicity. The omission criterion [active](TargetGenerationSeeds/Visible.lean) checks the original grids. [Completing a fit](TargetGenerationSeeds/Completion.lean) on the reference range leaves all complementary readings unchanged at every site, including their vanishing test.

## A fitted family with varying coefficients

Put the bilinear centers at grade six and the strength centers at grade seven. Add a family $G_i$ of bare inputs at grades $i$. Each $e_l$ may choose a finite list $x_1,\ldots,x_q$ of references and members of $\bigcup_iG_i$, and a compact coefficient ball $K$. With $B_{mn}$ the fitted mixture at $(\psi(m),\phi(n))$, the required relation is

$$
 \exists^\infty m\ \exists^\infty n\ \exists r\in K,\qquad
 B_{mn}e_l=\sum_j r_j B_{mn}x_j .
$$

Here each frequency means arbitrarily late indices in the given order. The inner choice can depend on the outer index. The list and the ball are fixed for the column. The coefficients are common to all insertions on the grid. There is no estimate on the norm of the full inverse mixing matrix.

Fix an admissible outer index. At the frequently occurring cutoffs, the slot relation holds in the actual normalized observable for every allowed cell configuration. Take a cluster point of the coefficients along these cutoffs. The inner limits then give **the same** coefficients for all insertions that are separated at this period. This follows by testing the limit at each individual insertion after fixing the cluster point. The argument uses [compactness of the coefficient set](TargetGenerationSeeds/Compact.lean). The tests may run through a noncompact family.

Take a cluster point again along the admissible periods. Any given separated word is eventually separated at those periods. [outer](TargetGenerationSeeds/Outer.lean) now gives a relation against every separated word. Lift the spectator labels through $\pi$, use the original word identification, and move the finite linear combination inside the slot. By [compressed](TargetGenerationSeeds/Limits.lean) the difference belongs to $I$. This proves the required membership for every complementary column using the offered representatives. A [fixed spanning family](TargetGenerationSeeds/Fixed.lean) for $\ker P$ is one sufficient case.

## The estimate and the final subspace

The [fitted inclusion](TargetGenerationSeeds/Seed.lean) sends the target rows to the original targets and additional bare rows to the empty-path columns. At the cutoff the full Gram sums keep both error indices. For every forward pair the reflected word is disjoint. Its limit is the correctly oriented Gram entry by [entry](TargetGenerationSeeds/Pairing.lean). The [nested estimate](TargetGenerationSeeds/Projection.lean) therefore uses the same finite exterior list, coefficients and approximant for all the words on that list. Projecting all the labels preserves supports. Conversely each lower label and exterior word lifts in its indicated space, with the same tests and lengths. This proves the equivalence [before_quotient](TargetGenerationSeeds/Equivalence.lean), including for a noninjective map.

By [generate_first](TargetGenerationSeeds/Compression.lean) the resulting scalar replacements use the span of the projected targets and $b(G_i)$ for $i<10$. There are only ten such grades. The sum of their bare spans is finite dimensional if each is. Its image has at most the same rank. Adding the target span costs at most twenty-six dimensions. This proves the [rank and generation assertions](TargetGenerationSeeds/Root.lean) with no estimate on how many differentiated labels there are.

The [application](TargetGenerationSeeds/Readout.lean) keeps the momentum, Ward, flux, interaction and other original data on this very subspace and the same projected words. It supplies no independent proof of the interacting error estimate or of those physical readings.
