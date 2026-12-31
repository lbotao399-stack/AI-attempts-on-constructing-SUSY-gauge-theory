# Inputs still needed for a result on the lattice

**Status.** This is a supplier inventory for the conditional theorem
[`SectorGap.conditional`](SectorGap/Application.lean). Its type is exactly
[`SectorGap.Claim`](SectorGap/Contract.lean). It is **not** the official
U1 inventory, a proof that the premises hold, or a grade. For the official
contract see [COMPLETION.md](../mass_gap_formal_20261227/COMPLETION.md).
The prior [scope review](REVIEW.md) and the new mathematics are separate.

## Current alternative with the same physical conclusion

[`RatioClaim`](SectorGap/Application.lean) uses a concrete massless
schedule. It requires a larger auxiliary coupling interval and disk
before selection. For this route the early estimates are exactly
the [five tests](ratio-windows.md) on one listing for that drive.
The list itself exists. Its volume bound, the relative magnetic
bound, small-box positivity, the twist comparison and the rational
sign test remain open. The larger disk is a genuine cost. The route
does not require a growth estimate on energy. A [relative panel](finite-currents.md)
may replace a raw chord without changing the implication.

After selection on the original interval, give a fitted massless
programme with [`SiteMean.Corrected`](SectorGap/CorrectedWords.lean).
This fixes the ordinary means and the ordered counterterm. The
contact comparison is required only when an actual coefficient
exceeds weight twelve. The remaining ordered and ordinary estimates
still use the same fitted data. The [short magnetic test](short-moments.md)
keeps the original nonzero margin. The input `Remaining` and the
independent axis or point test survive. The proof uses the same
`data_on_selection` and `registered_of_data` as the initial route.

[`GroupedClaim`](SectorGap/Application.lean) keeps all these early
conditions. After selection it uses [`SiteMean.Grouped`](SectorGap/BlockProgramme.lean).
Give [grouped derivative support](grouped-derivatives.md) on the
ordinary map, eventually at each period for each homogeneous label.
This supplies the full contact test for the all-weight counterterm.
Give the other large-torus estimates for the resulting ordered map.
There is no implication here from estimates for one map to those
for another.

[`JetClaim`](SectorGap/Application.lean) chooses the ordinary map by
the [symmetric lift](jet-representatives.md) of an input with the
same quarter and time symmetries and plus normalization. Grouped
support then follows by construction. All low words on both tori
through weight eleven and the original magnetic pair test are
preserved. Use `Remaining`, the other word estimates and the probes
on the resulting programme. In particular this does not transport
an arbitrary limit map across changes of representative.

These are sufficient inputs for one implication. They need not all
be supplied if another proof of the same physical statement exists.

## 1. What the theorem consumes

The [free comparison](free-jets.md) is supplied by
[FreeClosed](SectorGap/FreeClosed.lean) using #2121. It requires no
lattice data. The comparison does not supply the short-distance
frame or the upper bound on the mixed kernel.

There are two levels of quantifiers. First give the estimates on a
family. Then supply a programme whenever the selection procedure has
produced a good coupling and two cofinal index maps. These are genuine
obligations on the **same** family.

### Before selection

* Supply `fam : CouplingFamily`, the integer choices `j,l,K`, the proof
  `Energy.Lattices fam j l` and `0 < K`. There is no existential in
  `Claim` giving the first such family. Its interval must have positive
  length even after removing the left strip of width `C > 0`.
* Give `S : Energy.Disk fam`, the common subtraction `W` and
  `Energy.Formulas S W`. [`EnergyGrid.Local`](SectorGap/GridEnergy.lean)
  requests `PartitionBound`, `OnePoint`, `SmallEach` below `l*K`,
  `CouplingRate`, `ShiftBounds` and [three grid tests](energy-grid.md).
  The latter quantify over arbitrarily fine cutoffs. The comparison
  `family_iff` allows use of the original `FamilyEstimates` instead.
* One may intersect with countably many prescribed full-measure
  conditions `G n` on the cut interval. Using the predicate `True`
  everywhere needs no extra input.

### After selection

At **each** such coupling and for **each** cofinal selection having
`Energy.Choice` and `VacuumLower`, give `P : Programme` with `Fitted`
and `X : Xi.Auxiliary P` with `Blueprint X`. This permits a further
cofinal choice, but fixes the trajectory at exactly zero mass by equality.
The auxiliary short-period calculation and the main calculation use
one renormalization as required by `OneMap.Renorm`. The statements in
[Contract.lean](SectorGap/Contract.lean) are the authoritative types.

| Stage | Required input | What must be established |
|---|---|---|
| Parameters | `op, D, n, o`, `D.a₀ = 1/(32 * 3^r)` | Choices of moves, notes, named operators and ordered fields for the fitted regulator |
| Labels | `WordInputs.renorm, list` | Renormalization, subtractions, involutions, dimensions and identification of the microscopic labels |
| Large torus | `prescription, filled, reflection, many` | Contact and mass comparison, or exact mass zero with the lower contact test. Filled cells, reflection positivity and many-field bounds |
| Large torus symmetries | `rotation, flux, ward` | Rotations with the indicated choice and box flux, the half flux formula and the half Ward identity beside other insertions |
| Small torus | `pair, periodic` | [Three finite lists of moments](plaquette-moments.md) at gauge coupling zero on a [cover by periods](matching.md) with a common margin. Also [four signs per fixed word](period-words.md) for a countable spanning set of labels in the same scheme. The vacuum sign and the compensated price bounds follow from the construction |
| Joint word tests | [`paired : Fit.Paired X`](paired-words.md) | A calibration and two lists of scalar errors for each weight, then determinant inequalities on $d+1$ rows drawn from the two lattices and the coordinate bounds, with $d$ the free count at the output weight |
| Anomaly and sector running | [`AxisTest.Signal (zeroRen X) n`](three-entries.md) | Three nonzero coefficients on the time axis, or a [general matrix](two-points.md) with the named scalar entry nonzero. Alternatively use [`Probe.Paths`](one-pair.md) with [`Point.Two`](SectorGap/Two.lean) at four positions or the [reflected price](finite-price.md) |
| Separated functions | `PointInputs.labels, der` | Rotation of labels and derivative estimates for the resulting functions |
| Charges | `stress, spin, square, half` | Stress Ward, current spin, R-square and half multiplet. The nontrivial action follows from the frame |
| Ring | `charge, frame, expand` | Lattice charge, short-distance frame and the expansion estimate. The proof of the frame must be independent of the curl identity |
| Operator ranks | [`ranks : UV.MixedRanks P`](mixed-ranks.md) | Normalized mixed Gram tests for every label dimension with their small residuals and the correct free kernel |

The last four rows use `Remaining`. Its `points` field must apply to
every family of functions with `SeparatedWordsO` and `SmoothPoints`.
Its `limit` field must work for every reconstruction satisfying
`Chosen`, `Named` and `Action.Supplied` for these functions. In particular
the limit data cannot be supplied by assigning convenient fields to the
input placeholder `P.limit`. The construction actually replaces it.
[`MixedClaim`](mixed-square.md) uses `MixedSupply.Before` in place of
`Remaining` and removes only `square` in the charges row. The spin and
stress identities, the half multiplet and the short-distance rotation
comparison are needed before applying that argument.

[`DipoleClaim`](reflected-panel.md) replaces `spin` and `half` in this
last version by `Dipole.joint` at every selection. The physical price
is one upper bound on a real expression in 137 centered pairs at
the same two test positions. Neither a free choice of the coefficients
at each measured row nor an independently constructed limit is used.
The rotation comparison, dimension bounds, label operations and
stress Ward identity remain necessary.

[`PairClaim`](stress-pairs.md) removes the stress Ward input as well.
Replace `Dipole.joint` by `ReverseWard.price` for the same selection.
It keeps the original 137 readings and adds a finite table for each
weight through a growing cutoff. The same real multiplier fits all
four translations of every basis field and the improved stress tensor
in each table. The retained supercurrent Ward input is essential.
The remaining theory inputs are `charge`, `frame`, `expand` and `ranks`.
The forward proof and the converse are checked separately.

The word test for interaction and the mixed rank test have different
domains and neither implies the other here.

## 2. How the inputs are spent

[Suppliers.lean](SectorGap/Suppliers.lean) instantiates the closed
leaves using the pinned proofs from the
[lattice decomposition](../lattice_gap_dag_20261229/),
[reconstruction](../reconstruction_leaves_20261230/) and associated
proof packages. The inventory of packages and Git objects is in
[verify.py](verify.py). In the following table the word “obtained”
always means under the inputs in §1.

| Passage | Principal declarations | Result obtained |
|---|---|---|
| Disk to selection | `EnergyGrid.family_iff`, `Suppliers.familyClosed`, `ae_choice` | Common cutoff sequence, almost-everywhere coupling choice and lower bound |
| Grid to words | `Suppliers.kernel`, `Suppliers.words` | Grid and seam translations, lattice and torus translations, ordered kernel on the specified fields |
| Words to functions | `UV.functions`, `Suppliers.points` | Separated smooth functions, chessboard input and lattice facts on them |
| Functions to limits | `Suppliers.fields`, `UV.limits` | Word space, Poincaré action, real time fields, covariance and cyclicity, tube continuation and interchange used in the reconstruction |
| Anomaly | `UV.paths`, `UV.incompatible`, `UV.charge_facts` | The qualitative finite test excludes simultaneous vanishing of the trace terms. Reflection rules out either one vanishing |
| Field equations | `PhysicalSector.free_rank_all` (#2121), `FreeSamples.samples`, `FreeSamples.equations`, `FreeSamples.at_frame` | All-weight free rank inequality, finite tests and the field-equation bound using the frame at a single level, zero energy and label rotations |
| Square obstruction | `LatticeOpen.square_of_frame`, `Recon.squareNotClosed` (#2090) | Obtained from the same frame, label dimensions, field and Lorentz facts |
| Charges and ring | `Suppliers.small`, `Suppliers.limit`, `UV.part_of_facts` | Free facts, scalar step, regular kernel, charges from labels, total from charge, linear dilation, outer decay and small cluster on the constructed limit |
| Mixture to sectors | `Suppliers.vacua`, `Suppliers.discharge`, `UV.mixed_to_sectors`, `UV.null_of_sectors` | Disintegration, point products, smearing and continuation, sector rank control including the mixed null-field test |
| Periodic estimates | `PeriodBaire.moments_iff`, `boxes`, `limitsP`, `locality` | Common distributional bound on support boxes, simultaneous extraction and passage to real translations without any seminorm order prescribed on P |
| Transfer to P | `Handoff.of_joint`, `Fit.scalar_iff`, `Fit.all_iff`, `Fit.one_pair`, `Fit.paired_iff` | Null fields and derivatives at successive weights and a common field and number in the two expansions. Uses the frame and ordinary word limits |
| Periodic reading | `rules_of_positive`, `periodic_of_positive`, `Window.iff_recurrent`, `calibrate` | Empty word from magnetic positivity, lower margin from the finite set test through both limits |
| Common mass prescription | `fixed_period`, `Agrees.transport`, `mass_interval` | Same limiting words and vacua at zero mass and throughout a permitted positive interval, with the original order of limits |
| Interaction | `Three.probe`, `defect_chiral`, `cross_vanish`, `Three.running`, `Point.extra_two`, `direct` | One fixed smeared probe for the dilation contradiction, running in almost every sector and Ward obstruction to the four-point Gaussian identity |
| Registry | `Register.registry`, `Register.attach`, `Continuum.bundle` | Exact selected sector, all field and charge columns, original tags, compact stresses, circles and both raw odd shells |
| Application | `registered_of_leaves`, `NamedLimit.apply`, `here`, `of_programme` | Scalar on the named plus field, two distinguishable signs, the original U18 physical cut and the conull and massless conclusions |

[UVBuild.lean](SectorGap/UVBuild.lean) spells out the modified assembly
from the pinned `LatticeDag.Split` proofs. The original programme
can also be used by [forgetting](SectorGap/SectorPart.lean) the
second free-limit bound. Disintegration uses the field operators and
its closed leaves before invoking the sector bound to obtain the
null-field result. There is no use of a mixed null-field conclusion to
justify the disintegration that supplies it.

## 3. Relation to the scorecard

The labels below refer to the [diagnostic contracts](../mass_gap_h1_u1_progress_20261228/SCORE.md).
They locate the relevant mathematics. They assign no credit.

| Atoms | Contribution of this proof | Outstanding physical issue |
|---|---|---|
| U01–U02 | Retains the ordered overlap functional and the signed normalized insertion convention | No new finite-law grade |
| U03–U04 | Common disk, explicit grids, cofinal order and a comparison at mass zero | Produce the interacting estimates for this law through all scales, with the required subtractions and contact errors |
| U05–U06 | A single reconstruction through the pinned leaves, physical nonfreeness test, operator rank transfer and compact chart | Supply §1 for the actual limit, including one of the interaction tests and the sharp expansion bound |
| U07–U09 | The new proof can consume the resulting ordered estimates directly | Does not prove the original high-complement, rough-field or opposite-Weyl bounds. Any route using them still has to prove them on the chosen history |
| U10–U11 | [Sector selection](physical-sector.md), [distinct representations](phases.md), [real charges](supercharges.md), [sixteen closed products](closed-products.md), odd excitation and joint support | Actual sector construction and Ward data as in §1 |
| U12–U13 | Half identities, [general coefficients through weight twelve](quartic-order.md), [grouped coefficients at all weights](grouped-derivatives.md) and the physical-circle consumption of the multiplet | Physical Ward identities, high-weight estimates on the chosen scheme, field identification, anomaly and expansion estimates |
| U14–U17 | Tracks the calibrated square from the periodic and magnetic calculation to the physical field and both signs | Covered pair, period, ring and nonvanishing estimates on one actual family. The original marked-mode estimates remain unpaid |
| U18 | [Actual registry](registry.md), [original tagged application](tagged.md) with κ = 2, and both source thresholds | §1 and the original common physical sources. A specific prescribed subtraction requires a comparison. See §4 for the separate continuum theorem |
| U19 | Single composed conditional theorem with a separate contract and a replay test | Prove the inputs, settle the physical identification and approved statement, complete the official unconditional replay and obtain independent acceptance |

## 4. The two endpoints and the logical boundary

`PhysicalTarget` is a closed local research proposition.
`Claim` is the conditional implication that produces it, together
with the stronger family conclusions. A proof of the latter alone is
not an inhabitant of the former. The first native call
`NativeE4SourcePacket.terminal_of_circles` supplies the Ward
obstruction to Gaussianity before measuring a particular sign.
The threshold retained by `CheckedSector` comes from
`actualRNU18Terminal` on the selected registry. The
[source version](matching.md) uses `actualRNU18TerminalFromSource`
with an [explicit real subtraction](plaquette-moments.md). The
proof covers every magnetic geometry. Any other prescribed
subtraction satisfying both normalization bounds also works. The outputs
include agreement of the closed vacuum cuts, with no equality of
numerical thresholds assumed.

The separate call to `XuGap.MultipletChart.gap_from_continuum` is
**conditional on extra measurements**. [Registered.lean](SectorGap/Registered.lean)
lists the measurements. In particular one needs strong locality of
the bounded entries, and the stated spectator, test, tensor, comparison,
collision and surface estimates. The [one-field estimate](one-field.md)
on a weighted subsequence of vacuum moments suffices for the
locality part. The equality of the two
physical projections when the measurements exist does not give those
measurements. No implication from weak locality alone, no inference of
strong locality from a gap, and no choice of a vacuum-dependent mass
prescription is used.

Neither the name of the official target nor its evidence file has been
installed by this work. The conditional replay checks the research
theorem only. Human choice of statement, actual physical suppliers and
the distinct review required by the official contract are still needed.
