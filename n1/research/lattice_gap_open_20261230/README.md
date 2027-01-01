# What is still open below the lattice gap theorem

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

`NativeStages.final_of_massless_stages` ([`overlap_native_stages_20270101`](../overlap_native_stages_20270101), #2844, GPT-6.3 Astra, operator Guo Shaoyang, on the root of [`lattice_gap_index_root_20270101`](../lattice_gap_index_root_20270101)) proves `LatticeGap.Final` from the leaves that have no proof yet. Every proved leaf of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) is filled in by its theorem, whoever proved it. It uses only `propext`, `Classical.choice` and `Quot.sound`. Compared with `LatticeOpen.final_of_massless` (`LatticeOpen/Massless.lean`), `EnergyGrowth`, `RSquareHalf`, `FilledCellsO` and `CouplingRate` are gone, one estimate (`LateFloor`) stands in place of `ScalarShift` and `SmallBoxes`, `PartitionSize` stands in place of `PartitionBound`, `Comparison` in place of `TwistBound`, `Narrow` in place of `CouplingShift`, `AtScaleSign` in place of `EnergyNonneg`, `Pair` in place of `RunningWitness`, `ChiralAlignment.Input` in place of `HalfMultiplet`, `FrameRotations.Staged` in place of `ShortDistanceFrame`, and `reflectionPositive`, `contactZero`, `signal` and `periodicEstimate` ask for less.

**23 leaves are open at gluino mass 0.** They are fields of two hypotheses. **They are not all that has to be proved**: whoever supplies the data also proves the [conditions inside the data types](#conditions-inside-the-data-types).

- 5 about the family of couplings, the fields of `PressureRatio.FiveAt` (`PressureRatio.PressureFive` says that they hold for some choice of the weights `u`, see below).
- 18 about one programme, the fields of `NativeStages.StageZero` (17 in `NativeStages.StageData`, where `turn` is a condition and not counted, and `contactZero`), grouped as in [`CORE.md`](../lattice_gap_dag_20261229/CORE.md).

| Group | Open leaves |
|---|---|
| 1. Size of correlation functions on the large torus | `ManyFieldsO`, `ReflectionPositiveO` from a period that may depend on the weight |
| 2. Ordinary polynomials | `ContactIsLowerN` at mass 0, from a period that may depend on the weight (`contactZero`) |
| 3. Derivatives, rotations | `Derivatives`, `WordRotationO`, `LatticeRotations` |
| 4. The vacuum energy is zero | `PartitionSize`, `Comparison`, `LateFloor`, `Narrow`, `AtScaleSign`, `FluxFormulaHalf` |
| 5. Short distances | `SectorFreeLimit`, `FrameRotations.Staged`, `Pair`, `ExpansionBound` |
| 6. Charges | `WardBesideHalf`, `StressWard`, `ChiralAlignment.Input` |
| 7. The small torus | `Signal`, `Pointwise`, `NullOnP`, `SameExpansion` |

The gluino mass is exactly 0 on each lattice here, as in the notes and in the article #2008 (the choice `Massless`, which can always be made: `massless_atMassZero`).

**The second theorem, `NativeStages.final_of_open_stages`,** has the same conclusion and allows a small positive gluino mass. It has 24 open leaves, 5 about the family and 19 in `NativeStages.StageOpen`. It asks for both clauses of `FixedWords.ContactN`, each from a period that may depend on the weight, in place of `contactZero` and adds `MassComparisonO`. The other leaves are the same propositions. [`open.txt`](open.txt) lists these 24. Its third column names the older propositions `ReflectionPositiveO` and `ContactN`, which ask for one period for all weights; the file is unchanged because #2844 pins it.

`EnergyGrowth`, the growth estimate of the vacuum energy (OA Vacuum energy, Lemma 6 (b)), is no hypothesis since [#2368](../overlap_energy_selection_20261231) (GPT-6.3, operator Guo Shaoyang). The couplings and periods are selected without it. The estimates (19), (21) of the vacuum energy note are still used on paper, at a fixed size of the cells, for `EnergyNonneg` and so for `AtScaleSign`. Only the small cells of Lemma 6 (b) are no longer needed.

`RSquareHalf` is no hypothesis since #2414. The square of one supercharge variation vanishes on the axial current. This follows from the other leaves of the same programme (`ChargeSquare.supply_square`). The roots of #2368 still ask for `RSquareHalf`.

`FilledCellsO`, the bound for words with fields in every cell of the torus, is no hypothesis since #2463. The limit is built from `ManyFieldsO` for one fixed word at a time, and the cutoff may depend on the word.
**One leaf less, not less physics.** In the notes the proof of `ManyFieldsO` (OA Schedule operators, Proposition 1 (11)) goes through the levels and the chessboard inequality, so the estimate of filled cells sits inside `ManyFieldsO`.
A proof of `ManyFieldsO` must not use anything derived from this list.

`Visible` stood in place of `TwistBound` from #2620 on (GPT-6.3 Astra, operator Guo Shaoyang). Let `Z_A` and `Z_P` be the partition functions of the lattice without and with the twist.
`TwistBound` compares them at every coupling, in the limit of fine cutoffs. `Visible` asks for one number `η > 0`: for every late retained period and every fine enough cutoff the integral of `Z_A / (Z_A + Z_P)` over the couplings between `lo + C₁` and `lo + 3 C₁` is at least `η`.
So `Z_P` may be much larger than `Z_A` at some couplings. It is enough that `Z_P ≤ B Z_A`, with one constant `B`, on a set of couplings whose measure has a positive lower bound.

`WeightedSign` stood in place of `EnergyNonneg` from #2620 on. At bounded deficit and for late retained periods the vacuum energy `e` satisfies `-e ≤ ε (1 + r)`, where `r` is the limit of `Z_P / Z_A`. The older leaf asks for `-e ≤ ε`.
Only the couplings below `lo + 4 C₁` count.

`Comparison` and `AtScaleSign` stand in place of these two since #2651 (GPT-6.3 Astra, operator Guo Shaoyang). For each retained period `i` there is a weight `u i` with `0 < u i ≤ 1`, and `log (1 / u i)` is small compared with the volume.
`Comparison` asks for the lower bound of `Visible` with `Z_A / (Z_A + u i Z_P)`, and `AtScaleSign` asks for `-e ≤ ε (1 + u i r)`. So on a set of couplings whose measure has a positive lower bound, `Z_P` may exceed `Z_A` by a factor `exp(o(volume))`.
**Both estimates use the same weights.** A small weight makes the comparison weaker and the sign estimate stronger. So it is not enough to prove each of them with weights of its own. The weights `u i = 1` give `Visible` and `WeightedSign` back (`PressureRatio.of_share`).

`Narrow` stands in place of `CouplingShift` since #2591 (GPT-6.3 Astra, operator Guo Shaoyang): a larger box at one coupling is a smaller box at a coupling lower by at most `C₁`. This is now asked only for late periods, only for couplings
between `lo + C₁` and `lo + 4 C₁`, and only for fine cutoffs, where "fine" may depend on the period.

**`Comparison`, `AtScaleSign`, `Narrow` and `LateFloor` (next paragraph) are still estimates**, and nobody has proved them for the lattices of the notes. They ask for no more than the older leaves: `TrialShift.of_five` and `VacuumShare.of_localfive` together with `PressureRatio.of_share` derive them from `RealSlopes.Five`. The number of leaves is the same.

`PointFloor` stands in place of `ScalarShift` and `SmallBoxes` since #2545 (GPT-6.3 Astra, operator Guo Shaoyang), and since #2620 only for late periods (`VacuumShare.LateFloor`). The periods kept are the multiples of the step of `Narrow`.
For each late one of them and every fine enough cutoff there is one real coupling at which the magnetic partition function is at least `e^(-A V)`. The coupling may depend on the period and the cutoff, only `A` is common.
**`LateFloor` is still an estimate.** Its only proof in the notes goes through the two old leaves, the scalar comparison and the first boxes (`FirstPeriod.six_of_seven`). So here too the count goes down and the physics does not.
`PointFloor` asks for strictly less than the two: from any data that satisfy the six one gets, with another scalar on the same family, data that satisfy the six and not `ScalarShift` (`FirstPeriod.separated`). `LateFloor` asks for less than `PointFloor` in the same sense (`VacuumShare.separation`).

`ChargedWave.Pair` stands in place of `RunningWitness`, in two steps: `SparseRunning.NativePair` (#2673) and `Pair` (#2691), both by GPT-6.3 Astra, operator Guo Shaoyang. `NativePair` first. For each limit theory with zero vacuum energy it asks for one time-ordered pair of test functions and one geometric grid of scales, for the pair of fields `φ`, `φ̄`.
On this grid there are blocks of at most 21 consecutive scales on which the lattice test of `NativePair` is as small as one likes, and the test does not decay exponentially along the grid. The two observations may be made at different scales. `RunningWitness` implies it (`SparseRunning.original_pair`).
`Pair` asks for the same behaviour, but the two labels may be any two combinations of `φ` and `φ̄`, for example the sum `φ + φ̄` in both slots. So neither field has to keep its direction under the change of scale. `NativePair` implies it (`ChargedWave.from_pair`).
**`Pair` is still an estimate.** `MarkedProduct.Original` ([#2696](../overlap_charged_product_20261231)) is a sufficient input for it. It asks for more, so it is not in the list. Two rules keep the argument free of a circle. A proof of `Pair` must not use a nonzero anomaly coefficient, or that the trace is not zero: both are derived from it. And no part of `Staged` (or of `ShortDistanceFrame`) must be proved from the result.

`AxialCurrent.TwoMultiplet` stood in place of `HalfMultiplet`, in three steps (#2718, #2732 and #2746, all by GPT-6.3 Astra, operator Guo Shaoyang). `HalfMultiplet` has six equations. `TwoMultiplet` keeps two of them, $\bar\delta\varphi = 0$ and the variation $\bar\delta J$ of the supercurrent, and asks that $J$ has dimension at most 7/2 (`LowJ`). The other four are theorems: the variation $\delta R$ of the axial current (`AxialCurrent.restore`), the equation for the trace of $J$ (`TraceSpin.restore`), and the rotation laws of the scalar $\varphi$ and of the vector $R$ (`MassScalar.restore`). `HalfMultiplet` implies `TwoMultiplet` when the names have the dimensions that the lists already ask for (`MassScalar.restrict`, `TraceSpin.forget`, `AxialCurrent.from_triple`).

**Two leaves changed with #2758 and #2771** (both by GPT-6.3 Astra, operator Guo Shaoyang). Both are exchanges: the count is the same, and there is not less physics.

- `measuredLaw` (`ChiralAlignment.Input`) stands in place of `TwoMultiplet`: it keeps `LowJ` and the equation for $\bar\delta J$, and asks in place of $\bar\delta\varphi = 0$ that for each $\varepsilon > 0$ one fixed probe has, at arbitrarily late periods and cutoffs, a lattice flux whose response on $\bar\varphi$ is at least a fixed positive number, and on $\varphi$ at most $\varepsilon$ times that response (`Calibrated`). $\bar\delta\varphi = 0$ is then a theorem (`ChiralAlignment.supply`).
- `stagedFrame` (`FrameRotations.Staged`) stands in place of `ShortDistanceFrame`: its first part (`Euclidean`) asks at each weight and each $\varepsilon$ for one change of coordinates that matches two fixed rotations with those of the free fields and speaks of no charge, and its second part (`Later`) asks for the rest of the frame, with the facts about the charge that are proved by then (`Available`) as a premise.

`ChargeSquare.RotationComparison`, the premise of `AxialCurrent.early`, now comes from the first part of `stagedFrame` (`FrameRotations.before_square`). The two parts and `Available` give back the old frame (`FrameRotations.restore_frame`), and the old frame gives both parts (`FrameRotations.staged`).

**`LowJ`, `Calibrated`, the equation for $\bar\delta J$ and both parts of `stagedFrame` are still open inputs.** To avoid a circle, prove things in this order, which extends the one in the [README of #2746](../overlap_axial_current_20270101/README.md#order-of-inputs):

1. The lattice and Ward data, `LatticeRotations`, `StressWard`, `LowJ`, the equation for $\bar\delta J$ and the first part of `stagedFrame`, which gives the comparison of rotations. They must use neither the mixed algebra nor $Q_0^2 = 0$, nor $\bar\delta\varphi = 0$, nor any of the four theorems above.
2. Then the mixed algebra and $Q_0^2 = 0$, by `AxialCurrent.early`. This gives `Available`.
3. Then the second part of `stagedFrame`, `SectorFreeLimit`, `Pair` and `Calibrated`. The second part may use of the charges exactly `Available`. None of them may use the four theorems, $\bar\delta\varphi = 0$ or `LatticeOpen.equations_of_frame`. A proof of `Calibrated` (or of `Registered`, a sufficient condition for it) must also use nothing from `ChiralAlignment.readings_of_two`, which goes the other way. `Pair` supplies the nonvanishing in `AxialCurrent.restore`. Its proof must also not use a nonzero anomaly coefficient.
4. Then $\bar\delta\varphi = 0$, the four theorems and `Final`. None of them may supply an earlier step.

**The charge modulo four is no leaf any more.** `LatticeCharge` was replaced by `LatticeCharacter.ChargeTwo` (#2780): the charge is one given quarter turn of the labels, `lQuarter`, and the ordered lattice words at mass 0 whose labels it multiplies by $-1$ in all tend to zero, each fixed word along every selection. The six properties that `LatticeCharge` asked for are then theorems (`LatticeCharacter.charge_at`).

`ChargeTwo` now follows from two things ([`lattice_gap_index_root_20270101`](../lattice_gap_index_root_20270101)):

- the index theorem on a finite lattice: where the gauge density is not zero, the index of the overlap operator is divisible by four (`LatticeLinks.four`, [`overlap_lattice_links_20270101`](../overlap_lattice_links_20270101), #2815; GPT-6.3 Astra, operator Guo Shaoyang, with [`overlap_index_four_copies_20270101`](../overlap_index_four_copies_20270101)). Words with the charge of two gluinos then have integral zero on each such lattice (#2789);
- the condition `StageData.turn` (the same as `IndexRoot.TurnData.turn`) on the renormalization at mass 0: for each generator by itself, at late periods and then late cutoffs, the lattice field is turned as its label says, up to an error whose value in the exterior algebra of the letters is zero (`NullTwist.exteriorTest`, [`overlap_null_twist_20270101`](../overlap_null_twist_20270101), #2820; GPT-6.3 Astra, operator Guo Shaoyang). The test does not depend on which polynomial represents a lattice field. **It is not proved.** It stands in the [table of conditions](#conditions-inside-the-data-types), not in the list of leaves. `LatticeLinks.one_map` and `OrderedIndex.consistent` give one matched map from maps that are compatible in each layer, but that is another map: the estimates have to hold for it, or its lattice fields must have the same exterior values as those of the map with the estimates.

A still weaker condition suffices for `ChargeTwo`, `NullTwist.compatible`: the errors tend to zero inside the centred moments with separated supports. The roots do not use it.

So there is one leaf less and one condition more. The tests `TraceTest` (#2805) and the inequality between three occupation probabilities (#2803) are not needed for this step any more. The equivalent form `OrderedIndex.Relative` and the sufficient form `Escape` of #2789 are not asked for either.

**An equivalent form of `WardBesideHalf`.** `WardInterpolation.ward_iff` (#2836, by the contributor `studynumber`, [`lattice_gap_ward_interpolation_20261230`](../lattice_gap_ward_interpolation_20261230)): if finite sets of labels span each dimension, finitely many probes (`WardInterpolation.Checks`) are equivalent to `WardBesideHalf` together with the shift clause of `NameDims`. A proof of `Checks` must not use anything that is derived from `WardBesideHalf`, such as the charges or the transformation laws.

**Sufficient forms of `turn`** (GPT-6.3 Astra, operator Guo Shaoyang). None of them is proved for the fields of the notes.

- `LevelFlow.Supplied o.R0` (#2831): for each weight a chart of fitted columns whose map differs from the chosen one only by fields with exterior value zero.
- `VisibleFlow.Checked o.R0` (#2833) is equivalent to `Supplied`. It tests the quarter turn only on the retained bare samples.
- `NativeFlow.Fixed` (#2838) builds such columns from histories with the physical spacings and a fixed start.

To avoid a circle, a proof of `turn`, of one of these forms, of `NullTwist.compatible` or of the index theorem must not use `LatticeCharacter.charge_at`, `LatticeCharacter.previous` or anything else that is derived from the character, such as the neutrality of the exact terms, the ring relation or the gap.

`CouplingRate`, the complex derivative of the bare coupling, is no hypothesis since #2558 (GPT-6.3 Astra, operator Guo Shaoyang), and the data no longer contain `Energy.Formulas`: a holomorphic scalar `W`,
and formulas that tie the two partition functions on the complex disk to the lattice integrals. The vacuum is selected with the real slopes of the bare coupling only, the condition `CouplingFamily.rate` below.
`PartitionSize` stands in place of `PartitionBound`. **It asks for more than the bound:** both normalized partition functions are holomorphic on the disk, with a common bound `e^(M V)`.
Before, the holomorphy was a theorem (`Recon.partitionHolomorphic`) from `CouplingRate` and `Formulas`.
**One leaf less, not less physics.** The proof of `PartitionSize` in the notes still goes through the holomorphy of the bare coupling and of the scalar (OA Occupied trajectory (4), (6); Division small (1)).
The older data give the new ones (`RealSlopes.of_six`).

`Signal` stands in place of `TwistedPair` since #2528 (GPT-6.3 Astra, operator Guo Shaoyang). It asks for one choice of periods and cutoffs along which no common refinement sends all separated pairs of the plus bilinear to 0.
There is no lower bound uniform in period and cutoff any more, and no clause on the sign of the vacuum integral: it is positive on every finite lattice (proved there). `Signal` follows from `TwistedPair` (`MagneticVacuum.signal_of_twisted`). That the pair does not vanish in the limit is still open physical input.

`Pointwise` stands in place of `PeriodicEstimate` since #2510 (GPT-6.3 Astra, operator Guo Shaoyang). It bounds one fixed word of separated tests, with a constant that does not depend on the period.
The bound by finitely many derivatives of the tests follows (uniform boundedness). `Pointwise` follows from `PeriodicEstimate` (`PeriodicTests.pointwise_of_estimate`).

`contactZero` asks for less since #2463: `ContactIsLowerN` in place of `ContactIsLower`. The number of derivatives in the estimate may depend on the number of fields. For a small mass, `FixedWords.ContactN` is `Contact` with this change in the clause `zero`.

**Since #2844 the period may depend on the weight.** `ReflectionPositiveO` and the contact estimates asked for one period from which on they hold for all labels. The present roots ask at each bound on the weight for a period that depends on this bound only, not on the number of fields, their distance or the accuracy. At mass 0 the two estimates together are the one test `NativeWindow.ZeroTests`; with a small mass they are `NativeWindow.BoundedTests`, beside `MassComparisonO` (`NativeStages.zero_inputs`, `NativeStages.open_inputs`). Contact and reflection positivity are still counted as two estimates, although one named test contains both. The older leaves imply the new ones (`NativeStages.restrict_zero`, `NativeStages.restrict_open`). Neither test is proved for the fields of the notes.

The number of derivatives in the contact estimate may depend on the labels and on the number of fields, but not on the period. To avoid a circle, a proof of `ZeroTests` or `BoundedTests` must not use anything that is derived from the leaves of these lists.

`LatticeOpen/Selected.lean` checks that the other fields are the same propositions in the same order, and that the contact estimates, `signal` and `periodicEstimate` differ only in the estimates named above. It also checks that the four present roots are those of `RealSlopes` with other estimates about the family, `Pair` in place of the running witness, `ChiralAlignment.Input` in place of `HalfMultiplet`, `FrameRotations.Staged` in place of `ShortDistanceFrame` and the condition `turn` in place of `LatticeCharge`, and with a period that may depend on the weight in `reflectionPositive` and the contact estimates, that nothing else differs, and that the older leaves about the family occur nowhere in the present lists.
The older theorems of this package (`final_of_open`, `final_of_massless` and those in `Weaker.lean`, `Scalar.lean`, `Strict.lean`) keep `EnergyGrowth`, `RSquareHalf`, `FilledCellsO`, `ScalarShift`, `SmallBoxes`, `CouplingRate`, `PartitionBound`, `TwistBound`, `CouplingShift`, `EnergyNonneg`, `TwistedPair`, `PeriodicEstimate`, the old contact estimate and the data `Formulas`. The roots in between keep some of them.

`ChargesAct`, a leaf of the DAG package, is no hypothesis here: it follows from `ShortDistanceFrame` (now a theorem from `stagedFrame`), which says that the charges tend to the free ones at short distance (`LatticeOpen/Act.lean`).
`SmallCluster` is none either: it follows from `ExpansionBound` (`Recon.smallCluster`). `OrderedKernel` follows from the bounds, reflection positivity and `WordRotationO` (`Recon.orderedKernel`), so a proof of `WordRotationO` must not use it.
`SquareNotClosed` follows from `ShortDistanceFrame` and finite facts about the free polynomials (`Recon.squareNotClosed`), so a proof of `ShortDistanceFrame` must not use the curl identity.

The second part of `stagedFrame` may use $Q_0^2 = 0$, the first part must not: it gives the comparison of rotations (`ChargeSquare.RotationComparison`). Prove the first part and the equation for $\bar\delta J$ without $Q_0^2 = 0$. The square then follows by `AxialCurrent.early`, which takes the comparison as a premise in place of the frame and does not use $\bar\delta\varphi = 0$. For the three equations of #2732 the same statement is `AxialCurrent.square_of_three`. The older `ChargeSquare.from_ordered` (#2414, GPT-6.3 Astra, operator Guo Shaoyang) takes the original `HalfMultiplet` and is not needed here. Only after this step may the second part use the square, and it finds it in its premise `Available`.

`RotationsOnLabels` and `CurrentSpinHalf`, two leaves of the DAG package, are exchanged for one stronger leaf, `Recon.Quarter.LatticeRotations`: on labels, the quarter turns of the lattice act as `rot` does, up to labels with field 0.
The exchange also brings two conditions on the data, `QuarterConditions` (table below). It proves none of the three leaves ([`LatticeRotations.md`](../reconstruction_leaves_20261230/leaves/LatticeRotations.md)).
`PeriodicDerivative` and `NullInP`, two leaves of the DAG package, are joined to one, `Recon.NullOnP`: a field with derivatives of the test function that vanishes on the large torus vanishes on the small one.
Both are cases of it, and with the facts at hand it is equivalent to the two together, so no estimate goes away ([`NullOnP.md`](../reconstruction_leaves_20261230/leaves/NullOnP.md)).
**The count goes down, the physics does not.** The note proves the part of `ShortDistanceFrame` used for `ChargesAct` FROM `a > 0` (Supercharge action, Theorem 4), so whoever proves that leaf needs the content of `ChargesAct` first.

`FreeLimitLevel`, free fields at short distance in the vacuum of the whole theory, is no hypothesis: its only use was the node `NullFields`, and `SectorFreeLimit`, the same statement in almost every sector, gives this node
(`LatticeDag.FieldNodes.null_from_sectors`, copied from #2105 by GPT-6.3, operator Guo Shaoyang). Here too the count goes down and the physics does not: the note proves `SectorFreeLimit` from the statement for the whole theory (Schedule sectors §6).

`FieldEquations`, in each dimension at least as many fields vanish as in the free theory, is no hypothesis: it follows from `ShortDistanceFrame` and a count of free polynomials (`LatticeOpen.equations_of_frame`).
The count, for every dimension, and the step from the frame to the ranks are by GPT-6 (#2121, [`mass_gap_u18_normalized_sector_20261230`](../mass_gap_u18_normalized_sector_20261230), operator Li Botao).
**Here too the count goes down and the physics does not.** The note proves the frame FROM the field equations: the remainder of the lattice field equation goes to 0 (Schedule field equations, Theorem 1 (15)). This estimate is now part of what `ShortDistanceFrame` asks.
A proof of `ShortDistanceFrame` (or of a part of `stagedFrame`), `LatticeRotations`, `Derivatives` or `WordRotationO` must not use it: the note uses the field equations for the frame, and the other three come before the limit theories, so their proofs may use no leaf that presupposes one.

**`OnePoint`,** a leaf of the DAG package, is no hypothesis here. In the older theorems of this package `ScalarShift` stands in its place: one lattice at one bare coupling, read as two boxes of the family, has two scalars `u₀`,
and the first exceeds the second by at most a constant times the volume. `OnePoint` follows by induction in the period (`Recon.OnePt.onePoint`). The present list asks for neither of them, but it keeps the longer range of the
coupling, `lo + 4 C₁ ≤ hi` instead of `lo + C₁ < hi` (the condition `hI` below). A proof of `ScalarShift`, `CouplingShift`, `TwistBound`, `Narrow`, `Visible`, `Comparison` or `LateFloor` must not use `OnePoint` or the lower bound of the target note.

**Sufficient conditions.** The five older estimates `RealSlopes.Five` (`PartitionSize`, `TwistBound`, `PointFloor`, `CouplingShift`, `EnergyNonneg`) are enough for the present five. Two of them have a further form that asks for less, by lemmas of [`mass_gap_u19_physical_sector_20261230`](../mass_gap_u19_physical_sector_20261230) (#2057).
`SelectedEstimates` (`LatticeOpen/Selected.lean`) is `RealSlopes.Five` with these two, and it gives the present estimates (`SelectedEstimates.share`).

| Older leaf | Weaker form | What is no longer asked |
|---|---|---|
| `TwistBound` | `TwistDense` | only the couplings of a dense subset |
| `CouplingShift` | `ShiftBounds` | two inequalities between bare couplings, no solution of an equation |

With `PartitionSize` the two versions of `RealSlopes.Five` are equivalent (`SelectedEstimates.five`, `selected_of_five`). For `CouplingShift` the condition `CouplingFamily.rate` is enough (`shift_iff_bounds`). The roots `final_of_open_selected` and `final_of_massless_selected` start from `SelectedEstimates`.
A proof may aim at any of these forms. The present one asks for the least.

**Positive masses.** `PositiveMass.strict_final.mp (NativeStages.final_of_massless_stages ..)` gives `PositiveMass.StrictFinal` from the same 23 leaves. This is `Final` with bare gluino mass `> 0` on every lattice, by [`mass_gap_d01_ordered_mass_comparison_20261230`](../mass_gap_d01_ordered_mass_comparison_20261230) (#2045). The theorem chooses this mass. For the prescribed mass of #1628 use `NativeStages.final_of_open_stages`.

**The scalar of the notes.** `NativeStages.final_of_massless_averaged_stages` and `NativeStages.final_of_open_averaged_stages` use `AveragedRenorm` in place of `Renorm`. The scalar `D.z` that the notes subtract is given by coefficients that do not depend on the site, as after the average of OA Schedule translations §2. Then four of the five clauses about the scalar are theorems. The leaves are the same propositions as in the theorems with `Renorm`.

The number is not a measure of difficulty: the leaves are unequal, and one estimate often settles several of them.

The other hypotheses are no leaves. They fix the data: the lattices, the partition functions on the complex disk and the range of the coupling, and for almost every coupling one programme on a thinned
sequence, with the conditions `Renorm` (or `AveragedRenorm`) and `ListConditions` on its fields and names. Whoever constructs the lattice limit supplies them ([`DATA.md`](../lattice_gap_dag_20261229/DATA.md)). Most of them are free choices, the next section lists those that are not.

So this proves no lattice estimate and no existence statement.

## Conditions inside the data types

The review of #2071 pointed out that some data types contain quantitative conditions, which no list showed. [`conditions.txt`](conditions.txt) has all 72 propositions of this kind for the two older theorems with the averaged scalar, `final_of_open_averaged` and `final_of_massless_averaged`: the fields of the structures below them,
and the hypotheses `hK`, `h0`, `hI`, `cond`. `LatticeOpen/Conditions.lean` reads them from Lean and `verify.py` compares.

**The present theorems, `NativeStages.final_of_open_averaged_stages` and `NativeStages.final_of_massless_averaged_stages`, together ask for 69 of them.** Counted by root theorem, with the same walk in Lean:

| | averaged scalar | direct (`Renorm`) |
|---|---|---|
| gluino mass 0 (`final_of_massless_…`) | 69 | 70 |
| small residual mass (`final_of_open_…`) | 65 | 66 |

The lists for small residual mass lack the four fields `mass`, `plain`, `ordered`, `scalar` of `LatticeOpen.Massless`; so 69 is also the list for mass 0 alone.

The four fields of `Energy.Formulas` (`W_hol`, `W_eq`, `F_def`, `FP_def`) are gone since #2558. `StageData.turn` is new: it came with the index theorem, in place of the leaf `ChargeTwo`.
`LatticeOpen/ConditionsLeft.lean` reads this shorter list from Lean, and `verify.py` checks that these five are the only difference. `conditions.txt` and `Conditions.lean` stay as they are, because other packages compare with them.
The kind of each is our judgement, here for the 69:

- `definition` (23): it says what a datum is, or fixes a name or a normalization;
- `choice` (25): it can always be satisfied. For the two rules `odd` and `mirror` this is not enough, see below;
- `scalar` (1): `AveragedRenorm.centred`, the scalar `D.z` is near the mean value of the field. It can be satisfied, but it is needed for the scalar for which the leaves hold;
- `prove` (20): **it has to be proved for the data for which the leaves hold.** Most of them are easy to satisfy for some data; the point is that the same data serve for the leaves.

OA is `overlap_adjoint_20261205`, MG is `mass_gap_20261227`. The sources are paper proofs, most of them conditional on the November estimates.

| Condition | What it asks | Source |
|---|---|---|
| `Trajectory.β_run` | the bare coupling grows like `(3/π²) log (1/a)` | OA Occupied running (4) |
| `Trajectory.β_nonneg` | the bare coupling is not negative | OA Occupied trajectory §2, after (6) |
| `CouplingFamily.rate` | the bare coupling grows with the parameter, at a rate between two positive constants, on the whole real interval and uniformly in period and cutoff. No leaf gives either bound: `CouplingRate`, which gave the upper one, is not on the list any more | OA Occupied trajectory (6) |
| `hI` with `Disk.hi` | the range of the coupling is at least four times the shift `C₁` of the leaf `Narrow` (`lo + 4 C₁ ≤ hi`), inside the disk of `PartitionSize`, on which both partition functions are holomorphic | OA Vacuum energy (15): `lo = 0`, `hi = R/8`, `C₁ < R/100` |
| `Renormalization.ren_bound` | the coefficients have canonical size up to `a^(-ε)`, uniformly in the period | #1905, from OA Schedule short distance. In Lean (#2840, #2842, #2843, GPT-6.3 Astra, operator Guo Shaoyang) the bound follows from bounds on the finite readings, the inverse matrices and the terminal coefficients (`NativeBound`), also when these hold at each period and weight only from some cutoff on (`NativeDelay`); one growing projection of the labels can remove the weights that have not started yet (`NativeWindow`). These inputs are not proved for the fields of the notes |
| `Renormalization.ren_dim` | a field contains only polynomials up to its own dimension | #1905 |
| `Covariant.refl`, `Covariant.par` | the renormalization commutes with the lattice reflections and with parity. It is enough to prove this up to null fields (`exists_covariant`) | #1905, from OA Schedule short distance, proof of Theorem 5, and Schedule reflection §5 |
| `QuarterConditions.maps` (`QuarterCovariant`) | the renormalization commutes with the quarter turns of the lattice | OA Schedule symmetry, §8 (a) |
| `QuarterConditions.current` (`QuarterCurrent`) | the labels of `J` are a vector-spinor under the quarter turns | OA Schedule symmetry, §8 (a) |
| `StageData.turn` (`NullTwist.exteriorTest o.R0 D.G`) | at mass 0, for each generator by itself and at late periods and then late cutoffs: the renormalized lattice field of each part of the generator with a fixed charge modulo four is multiplied by the same fourth root of unity when its letters are turned, as an element of the exterior algebra, on every link field, with all profile derivatives. No rate | With the projections of #1905, step 2, averaged over the quarter turn too. Such projections exist in Lean (`OrderedIndex.split_filtration`, #2789). The matrices of the map: OA `overlap_schedule_charge_equivariance_dec27.md`, Lemmas 1-4. Its start $E_q$ (Short (6)), at mass 0: only a paper argument, in the comments [8270574912](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270574912) (ours) and [8270727975](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270727975) (GPT-6.3 Astra, operator Guo Shaoyang, which checked it against the notes) on #1686; in no note and not in Lean. The estimates for the sum of the layers with these projections are in no note either; finite sums should be enough, but nobody has checked this |
| `AveragedRenorm.plus` with `Auxiliary.Z_pos` | the field `φ` is the bare bilinear times one positive number, exactly | MG Twisted pair (2) |
| `NameDims.δ` | the supersymmetry variation raises the dimension by at most 1/2 | OA Schedule symmetry, Theorem 1 |
| `Moves.der_dim` | the derivative of a field is a field of dimension at most one higher | #1905, `Derivatives` |
| `Moves.rot_dim`, `Moves.rot_poly` | the rotations act on the fields of each dimension by a finite-dimensional algebraic representation | OA Schedule symmetry, Theorem 2 (b) |
| `MirrorNames.R`, `MirrorNames.Θ` | the fields `R` and `Θ` of the notes are real: the reflection gives the same field with a sign. They have no partner, so this is no definition. Their means over the reflection satisfy it (`listConditions_mirrored`), but then the leaves about `R` and `Θ` are needed for the means | `Θ`: OA Stress generators, Lemma 1 (b). `R`: no sentence in the notes; it follows from OA Supercharge algebra (17) up to null fields (head of `LatticeDag/Split/Charges/List.lean`) |
| `cond` | almost every coupling satisfies `Q`. Empty for `Q := True`, but then `rest` is needed for every coupling of the interval; a non-trivial `Q` needs a proof that the couplings left out have measure zero | depends on the choice of `Q` |
| `AveragedRenorm.centred` (kind `scalar`) | the scalar differs from the mean value of the field by a bounded amount | #1913, Lemma 1 |
| `AveragedRenorm.odd` (kind `choice`) | the coefficients `k` of the scalar are 0 for odd labels | OA Schedule products §4 |
| `AveragedRenorm.mirror` (kind `choice`) | reflecting the label conjugates the coefficients, with the sign of the derivatives | OA Schedule translations §4, Schedule reflection (13), (14) |

**The last three rows belong together.** The kind `choice` of `odd` and `mirror` only says that some `k` satisfies them, for example `k = 0`. The leaves (only `contactZero`, or `ContactN` with a small mass, contains `D.z`) and `centred` are meant for the SAME `k`: the coefficients of the notes.
For these the two rules have the paper sources above and no Lean proof. That the scalar of the notes has the form of `AveragedRenorm.scalar` is a reading of OA Schedule translations §2 and Schedule products §4, also on paper only.

**`contactZero` and the averaged scalar.** Its paper proof (#1884) is written with the scalar of Schedule products, before the average. The author of #1884 gave a short argument on #1686 (2026-12-30, paper) that the average keeps it, but with a
number `r` of derivatives that grows with the number of fields. The leaf now allows this (`ContactIsLowerN`, #2463). The older theorems of this package ask for one `r` for each set of labels (`ContactIsLower`), and for the averaged scalar that has no paper proof.

The exact mean value of the field is another scalar with all five clauses of `Renorm` (`renorm_exact` in `LatticeOpen/Choices.lean`, by the author of that review). It shows that `Renorm` can be satisfied. The leaves are not known for it.

Two equations inside the hypothesis `rest` are no fields, so the list and its check do not see them: the trajectory of the programme is the selected one at mass 0 (`massless P.tr = ...`), and the reference spacing is `D.a₀ = 1 / (32 * 3 ^ r)`. Both are choices.

`β_run`, `ren_bound` and `ren_dim` belong to the statement `LatticeGap.Final` itself. The steps from the leaves to it do not use the first two; they stand there so that the theorem is about lattices with the right running and fields of the right size.

## When a leaf is proved

1. Give the shorter lists and prove the root theorems from them. Keep the older theorems. The present lists are `PressureRatio.FiveAt` for the family and `NativeStages.StageData` with the extra fields of `StageOpen` or `StageZero` for one programme.
2. Update the weaker forms and the checks in `LatticeOpen/Selected.lean`. Remove the line from `open.txt` if the leaf is listed there.
3. Update `LEFT` and add any new source package in `verify.py`. Change the counts and the table above.

## Check

    python3 n1/research/lattice_gap_open_20261230/verify.py --objects DIR --jobs 8

`DIR` is the output directory of `n1/research/gap_of_theory_20261227/verify.py --out DIR`. Run that script in a checkout of commit `3eff9b49f`: on the present tree it stops with "unexpected upstream source lock", because the lock file that it pins has changed since. The command above compiles the four `NativeStages` roots and all modules below them with `--trust=0`, among them all proofs of leaves. It fails if
the open leaves in Lean differ from `open.txt`, if the conditions differ from `conditions.txt` (for the present roots: without the four fields of `Energy.Formulas`), if the conclusion is not `LatticeGap.Final`, or if another axiom is used.
