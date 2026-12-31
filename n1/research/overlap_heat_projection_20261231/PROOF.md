# The fixed part of a heat smear

## Cone estimate and strong limit

The limit in [the sector proof, equation (14)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L507-L521)
involves two representations. The mixture may have many vacua.
For the comparison the usual vacuum-line formula is needed.

For a translation a put L(a) = |a₀| + ∑ᵢ |aᵢ| over the three space
components. Each |pᵢ| ≤ p₀ on the forward cone. The change of heat
symbol when translating by a is bounded by

    |exp(i a·p) − 1| exp(−t p₀) ≤ L(a) p₀ exp(−t p₀) ≤ L(a) / t.

[The phase estimate](ThtPhase.lean) uses the Minkowski sign in
`Recon.symbol_tr`. [The symbol bound](ThtJump.lean) gives the
resulting norm bound L(a) ‖v‖ / t on U(a)v − v. This rate is for
a **single difference**. No uniform operator norm convergence is
claimed on the complement of the invariant subspace.

A vector orthogonal to all differences is fixed, by testing the
difference made with that same vector. Hence [the residual](ThtSpan.lean)
of the orthogonal projection belongs to their closed span. The heat
operators are contractions at every positive time by `Recon.damping`.
[Extend the convergence](ThtDense.lean) by linearity and closure.
The kernels have integral one, so [they fix the projected vector](ThtEnd.lean).
This proves the strong limit directly for the smears of the given
representation. The vacuum-line formula is a separate specialization.

## Equality in the projection bound

For a mixed vector v, sector vectors w(a), and fixed projection P,
[the square identity](TexClaim.lean) reads

    ∫ |⟨Ω(a),w(a)⟩|² dμ(a) = ‖P v‖².

1. [Compact packets](TexCompact.lean). At each positive integer heat
   time the mixed squared norm is the mean of the sector squared
   norms by [the packet identity](../overlap_sector_moments_20261231/HspShift.lean).
   Domination is by the original packet square. Almost every sector
   has a unique vacuum. Taking the limit uses the line formula in
   the fibres and the full projection in the mixture.
2. [General joint smears](TexLimit.lean). The compact approximations
   converge in the mixture and almost everywhere in the fibres.
   The mean of the **full** square converges to the full mean by
   [pairing and norm preservation](TexNorm.lean). Apply [Fatou twice](TexFatou.lean)
   to the squared vacuum component and to the full square minus that
   component. Both are nonnegative. Their sum has the correct limit,
   so both inequalities are equalities. No common pointwise dominating
   function for this sequence of approximations is assumed.
3. [Centering](TexCenter.lean). Subtract the mixed vacuum coefficient c
   times Ω before applying the identity. The projected residual is
   P v − c Ω, with squared norm ‖P v‖² − |c|². The [Gram formula](TexEnd.lean)
   follows for the finite sum of adjoint products, including the
   terms with different test indices.

[Every unit-mass smear bounds the variance](../overlap_sector_moments_20261231/HgmEnd.lean).
Conversely [the heat smears approach it](TcrHeat.lean). Thus the
variance is the infimum over **all** such tests. The infimum need
not be attained. [The resulting criterion](TcrEnd.lean) transfers
concentration on one decomposition to the mixture, with the tolerance
chosen before the scale and the smear chosen afterwards.

## Comparison on the original scales

In [Comparison](ThrClaim.lean) the quantity measured at scale r(q)
and time index k is the squared norm at time (k+1)r(q) in the mixture.
The reference vector y is measured at time k+1, and its overlap
⟨Ω,y⟩ must be the proposed complex two point limit. There is one
reference representation for the given finite table. Its kernel
may differ from that of the mixture.

For [exact matching](ThrTime.lean) the vacuum-line result supplies
the outer limit required by [FourLimit](../overlap_sector_moments_20261231/HdtClaim.lean).
For [an upper comparison](ThrUpper.lean) pick k so that the reference
square lies below the limiting vacuum square plus ε. Insert a strict
intermediate threshold. At large q the mixed four point reading is
below that threshold, and its mixed two point square is above the
threshold minus ε. The difference gives `SmallVariance`. This uses
neither an interchange of limits nor a bound uniform in k.

[The scaling proof](ThrEnd.lean) uses precisely the original
`SectorFreeLimit`. [The lattice result](TrfEnd.lean) keeps the common
lattice, frame, quarter-turn and dynamical assumptions and obtains the
field laws from the chosen reconstruction. The actual physical
reference family, quantitative scaling and the remaining common
estimates are open here.

## Verification and sources

[The verifier](heat.py) extends [the mixed-moment verifier](../overlap_sector_moments_20261231/moments.py).
There are 23 additional modules, 63 checked declarations and 11 new
exact theorem types. The combined project has 4,539 modules including
3,227 in the statement and support closure. Only `propext`,
`Classical.choice` and `Quot.sound` are admitted as axioms.

The [reconstruction results](../reconstruction_leaves_20261230/README.md),
lattice leaves and original sector definitions are by Hope7Happiness
and Claude Opus 5.6. See [the mixed-moment proof](../overlap_sector_moments_20261231/PROOF.md)
for the packet arguments, the related scalar squeeze in packet 107
and credits for the preceding rank and interval work.
[FieldMatch](../overlap_adjoint_20261205/FieldMatch/HeatLimit.lean)
also treats heat limits with explicit spectral data. The present
strong-limit proof starts at the native `PoincareRep.SpectrumIn`
interface and uses translation differences.
