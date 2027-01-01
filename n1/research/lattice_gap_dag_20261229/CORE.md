# The leaves that need physics

`final_of_core` proves the final theorem from the leaves in `WANTED.md`. Most of them are general mathematics or exact identities on a finite lattice; we prove those. This file lists the others: a uniform estimate,
the renormalization group, or a physical input. They are grouped by what a proof would have in common, so one estimate often settles a group.

"In the notes" means a paper proof with the stated conditions. Almost all are conditional on the estimates of the November manuscript, which nobody has checked in Lean. Quotations are in [CONSISTENCY.md](CONSISTENCY.md).
OA is `n1/research/overlap_adjoint_20261205/`, MG is `n1/research/mass_gap_20261227/`.

**All leaves of groups 1 to 7 are about one set of fields**: those of the notes, on one trajectory (group 4). Whoever supplies the fields proves these leaves for them ([DATA.md](DATA.md)), and also the conditions inside the data types (for example `ren_bound`, `β_run`, `rate`), which are in no list of leaves: see the [table of the open package](../lattice_gap_open_20261230/README.md#conditions-inside-the-data-types).

## The estimates: what has to be shown once

One row is one estimate; the core leaves in it share it, and the cited place derives them from it. The grouping is ours, read from the notes: please correct it if you see it differently.
Row 1 comes first, the cited proofs of most other rows use it.

| | estimate | core leaves that follow | in the notes |
|---|---|---|---|
| 1 | Local size: the fields in one cell have a bounded weight, uniformly in cutoff and period, however many cells are filled (renormalization group, U03, U04) | `FilledCellsO` (not needed for `Final` since #2463 (`FixedWords.final_of_massless_seven`); the definition and the older roots stay), `ManyFieldsO`; at a fixed small volume `PeriodicBound` | OA Schedule limits §3 (6), §4 (8); Schedule operators, Proposition 1 (11) |
| 2 | The gluino mass term is small on every scale | `MassComparisonO` | #1628, `products.md` §4 (4) |
| 3 | A contraction inside one field goes to 0 against the renormalized field | `Contact` | #1884 Theorem 3; #1910 Theorem 2 |
| 4 | The lattice equations and derivatives of the fields hold up to a remainder that goes to 0, with the same coefficients on both tori | `Derivatives`, `FieldEquations`, `NullInP` | OA Schedule field equations, Theorem 1 (15); Schedule derivatives (2), (8); #1905 |
| 5 | The lattice axes are irrelevant in the limit | `Rotations` | OA Schedule rotations, Theorem 3 |
| 6 | The Ward identities of the supercurrent hold in the limit, also beside other fields and around the torus | `ConservedBeside`, `ChargeScale`, `FluxFormula` (smaller: `WardBesideHalf`, `OuterDecayHalf`, `FluxFormulaHalf`) | OA Schedule symmetry, Lemma 1, Theorems 1, 2 (a); Vacuum energy, Lemma 4 |
| 7 | Both partition functions have size `e^{±(constant) V}`, the upper bound on a complex disk of couplings | `PartitionSize`, `OnePoint`, `SmallBoxes`; the list for `Final` has `PartitionSize` itself (#2558) and in place of the last two one lower bound, `FirstPeriod.PointFloor` (#2545), since #2620 only for late periods (`VacuumShare.LateFloor`) | OA Division small (1); Division periods (3); Vacuum energy, Lemmas 1, 3 |
| 8 | Reflection positivity orders the two boundary conditions | `TwistBound`; since #2620 the list for `Final` asks only for a mean share, since #2651 up to a factor `exp(o(volume))` (`PressureRatio.Comparison`) | OA Vacuum energy, Lemma 2 |
| 9 | The bare coupling as a function of the renormalized one, with the same constants for all boxes | `CouplingRate`, `TwoBoxes`; since #2558 the list for `Final` asks only for the real slopes, `CouplingFamily.rate`, and since #2591 for `TrialShift.Narrow` in place of `TwoBoxes` | OA Occupied trajectory (4), (6); Vacuum energy (15), (16) |
| 10 | The trace of the stress tensor on small cells, with a constant that knows only the deficit of the box | `EnergyNonneg` (`EnergyGrowth` is not needed since #2368); since #2651 the list for `Final` asks for `PressureRatio.AtScaleSign`, with the weights of row 8 | OA Vacuum energy (13), (19)-(21), Lemmas 6, 7 |
| 11 | Asymptotic freedom: at short distance the correlations of two and of four fields are free up to an error that goes to 0 | `SectorFreeLimit` | OA Schedule short distance, Theorem 1 (9); Schedule sectors §6 |
| 12 | The running of the coupling at short distance, in the continuum limit and in a finite box | `LogLower`; in the finite box `FluxFormula` | OA Running witness, Theorem 2 (19); in the box Trace action (16) |
| 13 | The short distance expansion with a bound on its remainder | `SquareNotClosed`, `SameExpansion` | OA Curl identity §§2-5; Schedule expansion, Theorem 1 (2); MG Periodic functional §5 (9) |
| 14 | On the small torus with flux the zero modes give a lower bound, uniform in the cutoff | `TwistedPair` (not needed for `Final` since #2528 (`MagneticVacuum.final_of_massless_seven`); the definition and the older roots stay); in its place the weaker `MagneticVacuum.Signal` | MG Twisted pair (4), (10) |

Row 12 serves two leaves in two forms. `FluxFormula` needs the theorem of the witness note in the finite box, (16) of the trace note. The leaf `LogLower` must not be used there: it has the premise that the vacuum energy is zero, and `FluxFormula` is used to prove that, so the argument would be circular.

**The smaller leaves** of [SPLITS.md](SPLITS.md) belong to the same estimates. Take them instead of a leaf marked MIXED, and instead of `Rotations`, `PeriodicBound`, `ChargeScale`, `LogLower`, `ConservedBeside`, which follow from them:

| estimate | smaller leaves |
|---|---|
| 1 | `PeriodicEstimate` (not needed for `Final` since #2510 (`PeriodicTests.final_of_massless_seven`); the definition and the older roots stay); in its place the weaker `PeriodicTests.Pointwise`. `OrderedKernel` |
| 4 | `PeriodicDerivative` |
| 5 | `WordRotationO`, `RotationsOnLabels` |
| 6 | `WardBesideHalf`, `OuterDecayHalf`, `StressWard`, `CurrentSpinHalf`, `RSquareHalf` (not needed for `Final` since #2414 (`ChargeSquare.final_of_massless_seven`); the definition and the older roots stay), `HalfMultiplet` (since #2746 the list for `Final` asks for `AxialCurrent.TwoMultiplet`: the level of `J` and two local equations, which follow from this leaf and the dimensions of the names; since #2758 for `ChiralAlignment.Input`, with a test of the flux in place of one of the two equations; still open), `ChargesAct`, `FluxFormulaHalf` |
| 11 | `ShortDistanceFrame` (since #2771 the list for `Final` asks for `FrameRotations.Staged`: first the comparison of rotations without a charge, then the rest with `Q₀² = 0` as a premise; still open) |
| 12 | `RunningWitness`; since #2673 the list for `Final` asks for `SparseRunning.NativePair`: one ordered pair of tests on a grid of scales. Since #2691 it asks for `ChargedWave.Pair`: the same for two combinations of `φ` and `φ̄` that may be chosen. It is still an estimate and follows from this leaf |
| 13 | `ExpansionBound`, `SmallCluster` |
| new: the charge modulo four is a symmetry on the lattice at mass 0 | `LatticeCharge` (no longer on the list for `Final`: it follows from the index theorem on finite lattices and from the condition `IndexRoot.TurnData.turn` on the renormalization, which is not proved) |

The 25 leaves one by one, grouped by subject. `FreeLimitLevel`, the same statement as `SectorFreeLimit` for the vacuum of the whole theory, was one more. It is no hypothesis any more (`null_from_sectors`); the paper proof of `SectorFreeLimit` uses it, so there is one leaf less and not less physics:

## 1. Size of correlation functions on the large torus

| leaf | in words | place | what is missing |
|---|---|---|---|
| `FilledCellsO` (not needed for `Final` since #2463 (`FixedWords.final_of_massless_seven`); the definition and the older roots stay) | with at most `k` fields in each cell of the whole torus, a word is at most `K` to the number of cells; `K` knows neither period nor cutoff | OA Schedule limits §3 (6); averaged scalar: #1913 §1 | the renormalization group estimates of U03, U04. The steps after them are proved in Lean (#1766). The route through a uniform trace estimate is closed (`mass_gap_u04_spectral_pressure_obstruction_20261230`) |
| `ManyFieldsO` | the same for any number of fields at distance `ε`, with a power of `1/ε` for each field | OA Schedule operators, Proposition 1 (11) | the same estimates: the proof in the notes goes through the levels and the chessboard inequality, so the estimate of filled cells is part of it. It must not use anything derived from the list of leaves |
| `MassComparisonO` | at a fixed period, the small gluino mass changes no word in the cutoff limit | #1628, `products.md` §4 (4) | the size of the mass term on each scale. The only leaf that compares masses |

## 2. From the fields of the notes to ordinary polynomials

| leaf | in words | place | what is missing |
|---|---|---|---|
| `Contact` | the notes remove contractions inside a field, `Final` does not; at a fixed period this changes no word in the cutoff limit; for labels in `D.G`. Since #2463 the number of derivatives may depend on the number of fields (`ContactIsLowerN`), and since #2844 the first period may depend on the weight of the labels | #1884 Theorem 3; #1910 Theorem 2 | the estimates marked there, for all dimensions, also at positive mass and on the torus with its period |

## 3. The fields: derivatives, field equations, rotations

| leaf | in words | place | what is missing |
|---|---|---|---|
| `Derivatives` | the derivative of a renormalized field is a renormalized field of the same map. The only place where "these are all fields" enters | OA Schedule derivatives (2), (8); #1905 Lemmas 1, 2 | that the new labels of each dimension can be normalized at one interior level for all selections (paper, open review) |
| `FieldEquations` | in each dimension at least as many fields vanish as in the free theory | OA Schedule field equations, Theorem 1 (15) | the remainder of the lattice field equation goes to 0. No separate leaf in the [open package](../lattice_gap_open_20261230): it follows there from `ShortDistanceFrame` and a count of free polynomials (#2121), and this estimate is needed for `ShortDistanceFrame` |
| `Rotations` | the limit is invariant under all rotations, and the fields rotate as in the free theory. Needs vacuum energy zero | OA Schedule rotations, Theorem 3; Schedule symmetry, Theorem 2 | the irrelevance of the lattice axes |

**Rule against a circle.** The note proves `ShortDistanceFrame` from the field equations. A proof of `ShortDistanceFrame` (or of a part of `FrameRotations.Staged`), `RotationsOnLabels` (or `LatticeRotations`), `Derivatives` or `WordRotationO` must not use the theorem `LatticeOpen.equations_of_frame`.

## 4. The vacuum energy is zero

One family of partition functions with its continuation to complex couplings (`Energy.Disk`); eight statements about it. `familyLeaves_of_core` does the rest, for almost every coupling.

| leaf | in words | place | what is missing |
|---|---|---|---|
| `PartitionSize` | both partition functions are at most `e^{M V}` on a disk of complex couplings and holomorphic there (in `final_of_lattices` only the bound, `PartitionBound`; the list for `Final` asks for both since #2558, and the paper proof of the holomorphy uses that of the bare coupling) | OA Division small (1); Vacuum energy, Lemma 1 (b) | for the twisted boundary condition the note refers to the untwisted packets and does not go through them again: the weakest point of this group. This part (Lemma 1 (a), (b) and the bound for the twisted condition) is claimed by upstream on #1686, paper |
| `OnePoint` | on each lattice, at one real coupling, `Z_A ≥ e^{-A V}` | OA Division small (2)-(5); Division periods (3) | flat gauge fields: for some that are not gauge equivalent to the trivial one the lattice Dirac operator has zero modes, and the Pfaffian vanishes. A direct lower bound on a large box has to deal with them; for this there are only partial results (U01). The notes avoid it: in the first boxes they keep only links near the identity, where the antiperiodic signs keep the eigenvalues away from 0, and a large box is a smaller one with one more step. The article (#2008, chapter 14, Problem 3) says that a reader should examine whether this is complete |
| `TwistBound` | in the limit `Z_P ≤ Z_A` | OA Vacuum energy, Lemma 2 | not needed for `Final` since #2620 (`VacuumShare.final_of_massless_share`); the definition and the older roots stay. In its place stands `VacuumShare.Visible`: the integral of `Z_A / (Z_A + Z_P)` over a fixed interval of couplings has a positive lower bound, uniform for late periods and fine cutoffs. Since #2651 `PressureRatio.Comparison` asks for this with `u Z_P`, for a weight `0 < u ≤ 1` with `log (1 / u)` small compared with the volume. It is still an estimate and follows from this leaf |
| `SmallBoxes` | in the first boxes `Z_P` is not small | Lemma 3 | not needed for `Final` since #2545 (`RealSlopes.final_of_massless_five`); the definition and the older roots stay. In place of this leaf and of `ScalarShift` (for `OnePoint`) stands `FirstPeriod.PointFloor`: for each retained period and every fine cutoff one coupling with `Z_P ≥ e^{-A V}` (since #2620 only for late periods, `VacuumShare.LateFloor`). It is still an estimate, and its only proof in the notes goes through the scalar comparison and the first boxes |
| `CouplingRate` | the bare coupling moves with the renormalized one at a bounded rate | OA Occupied trajectory (6) | not needed for `Final` since #2558 (`RealSlopes.final_of_massless_five`); the definition and the older roots stay. The real secant bounds `CouplingFamily.rate` are a condition on the data, and the paper proof of `PartitionSize` still uses this leaf |
| `TwoBoxes` | a larger box at one coupling is a smaller box at a slightly smaller coupling | Vacuum energy (15), (16) | the shift `C₁` is the same for all boxes. For the lattices of the notes only this clause is left: the leaf `CouplingShift` ([SPLITS.md](SPLITS.md)). The list for `Final` asks for `TrialShift.Narrow` since #2591, the same comparison only for late periods, fine cutoffs and a part of the couplings; the definition and the older roots stay |
| `EnergyGrowth` | the energy density grows less than any exponential of the deficit | Lemma 6 (b) | the bounds on small cells (19)-(21); not needed for `Final` since #2368 (`SlopeSelection.final_of_massless`); the definition and the older roots stay |
| `EnergyNonneg` | at bounded deficit it is not negative for large boxes | Lemma 7 (22) | compactness with a coupling that varies with the box. Not needed for `Final` since #2620: `VacuumShare.WeightedSign` allows an error `ε (1 + r)`, `r` the limit of `Z_P / Z_A`; since #2651 `PressureRatio.AtScaleSign` allows `ε (1 + u r)`, with the weights `u` of `Comparison`. It is still an estimate and follows from this leaf; the definition and the older roots stay |

The last two, and the bounded `κ` in the next group, use the same estimate (19)-(21) and the trace identity (13).

| leaf | in words | place | what is missing |
|---|---|---|---|
| `FluxFormula` | on one large lattice the flux of the supercurrent around the other one is `κ` times the energy density | Vacuum energy, Lemma 4; assembled in `overlap_flux_fixed_period_dec30.md` (#1999) | written on paper, conditional on the notes that it cites. It follows from the smaller leaf `FluxFormulaHalf`, where `J̄` is by definition the reflection of `J`: prove that one. `n.J`, `n.Jb` are defined as its limits; `n.Jb` is the reflection of `n.J`, because the vector of the reflected current is the conjugate and `U_{i,N}` commutes with the reflections (Matching §1). The trace identity in it uses the running of the coupling (Running witness, Theorem 2) in the finite box, so this leaf needs the estimate of row 12 too |
| `ConservedBeside` | the supercurrent is conserved beside other fields, also if the energy is not zero | OA Schedule symmetry, Lemma 1 (a) | #1737 proves it from the charges, so only for energy zero. It follows from the smaller leaf `WardBesideHalf`, which has the variation of the fields too: prove that one |

## 5. Short distances

| leaf | in words | place | what is missing |
|---|---|---|---|
| `SectorFreeLimit` | in almost every vacuum, for two fields at a small scale the limit is that of free fields: only fields that vanish for free fields vanish in the limit | OA Schedule sectors §6, from Schedule short distance, Theorem 1 (9) | asymptotic freedom, uniformly in period and cutoff. Two limits: the mean over the vacua (that Theorem 1) and the variance (14), which is the same theorem for four fields. Upstream writes the reduction |
| `LogLower` | `⟨φ φ̄⟩` at distance `r` is a non-zero multiple of `r²/(log r)²` in our units | OA Running witness, Theorem 2 (19) | the running of the coupling in the continuum limit. It gives the anomaly |

## 6. Charges

| leaf | in words | place | what is missing |
|---|---|---|---|
| `ChargeScale` | the supercharge raises the dimension by 1/2, and `{Q, Q̄}` is a positive multiple of the momentum | OA Schedule symmetry, Theorem 1 | the Ward identities in the limit |
| `SquareNotClosed` | in dimension 4 the left scalar of right weight 2 is not closed under `Q̄_-`, given that the anomaly is not 0 | OA Curl identity, Theorem 1 (a), (b), §§2-5 | the paper proof puts two thin fields next to a shell around `φ`; the size of the remainder of this expansion. Parts are merged with assumptions (`CommonRing`, `ThinShell`, `ThinSignal`) |

## 7. The small torus with 't Hooft flux

| leaf | in words | place | what is missing |
|---|---|---|---|
| `TwistedPair` | the two-point function of the plus bilinear stays above a fixed fraction of the vacuum integral | MG Twisted pair (4), (10) | not needed for `Final` since #2528; the weaker `MagneticVacuum.Signal` is enough: along one choice of periods and cutoffs the pairs do not all tend to 0 in any refinement. The definition and the older roots stay. For the old leaf: a lower bound that is uniform in the cutoff; the four zero modes give the sign |
| `PeriodicBound` | separated words are bounded by the vacuum integral, uniformly in the period | OA Schedule limits §4 (8); MG Periodic functional §3 | the same estimates as group 1, at fixed volume |
| `NullInP` | a field that is 0 on the large torus is 0 on the small one | §1 assertion 2, §4 (7) | the field equations of group 3 with the same coefficients on both tori |
| `SameExpansion` | the short distance expansion of a pair is the same on both tori | §5 (9) | the coefficients come from scales far below both periods |

## What does not belong here

18 leaves contain an estimate **and** routine work; they are marked MIXED in `CONSISTENCY.md`. Their estimates are those of the groups above. [SPLITS.md](SPLITS.md) has smaller leaves below 17 of them.
The old texts do not change; each of the 17 is a theorem from smaller ones. If you want to work on one of the 18, take its smaller leaf in the table above.
