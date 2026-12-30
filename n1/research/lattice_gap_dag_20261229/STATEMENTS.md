# The exact proposition for each leaf

Generated from the Lean files. To prove a leaf means: a Lean theorem whose type is the third column, with the propositions of the last column as hypotheses. All names are in the namespace `LatticeDag`.
`P` is the programme, `D` the data of the notes on the large torus, `X` those on the small torus, `E` the Euclidean functions with the label operations, `n` the list of names, `o` the ordered fields, `S` the partition functions on
a complex disk. For closed leaves no data occur. `DATA.md` says which data to use, `WANTED.md` what is known about the proof. `LatticeDag/Freeze.lean` checks the texts and the premises.

| leaf | hypothesis of the final theorem | proposition | premises |
|---|---|---|---|
| `Grid` | `BoundsLeaves.grid` | `BoundsSplit.Grid D` | none |
| `GridTranslation` | `BoundsLeaves.translation` | `BoundsSplit.GridTranslation D.raw` | none |
| `ChargeScale` | `ChargeLeaves.scale` | `Charges.ChargeScale P` | none |
| `LabelAlgebra` | `ChargeLeaves.algebra` | `Charges.LabelAlgebra P` | none |
| `ChargeSpin` | `ChargeLeaves.spin` | `Charges.ChargeSpin P` | none |
| `ChargeAction` | `ChargeLeaves.action` | `Charges.ChargeAction P` | none |
| `ChiralLabels` | `ChargeLeaves.chiral` | `Charges.ChiralLabels P` | none |
| `CurrentVariations` | `ChargeLeaves.variations` | `Charges.CurrentVariations P` | none |
| `Reflection` | `ChargeLeaves.reflection` | `Charges.Reflection P` | none |
| `PowerDecay` | `ChargeLeaves.decay` | `Charges.PowerDecay P` | none |
| `LogLower` | `ChargeLeaves.log` | `Charges.LogLower P` | none |
| `Chessboard` | `FieldLeaves.chess` | `FieldNodes.Chessboard P E` | none |
| `FluxAtRealTime` | `ClosedPart.real` | `Energy.FluxAtRealTime` | none |
| `PartitionSize` | `Energy.CoreLeaves.size` | `Energy.PartitionSize S` | none |
| `PartitionBound` | `Energy.FamilyEstimates.bound` (in place of `PartitionSize`, `final_of_lattices`) | `Energy.PartitionBound S` | none |
| `PartitionHolomorphic` | `hol` of `final_of_lattices` | `Energy.PartitionHolomorphic` | none |
| `OnePoint` | `Energy.CoreLeaves.point` | `Energy.OnePoint S` | none |
| `TwistBound` | `Energy.CoreLeaves.twist` | `Energy.TwistBound S` | none |
| `SmallBoxes` | `Energy.CoreLeaves.small` | `Energy.SmallBoxes S k` | none |
| `CouplingRate` | `Energy.CoreLeaves.coupling` | `Energy.CouplingRate S` | none |
| `TwoBoxes` | `Energy.CoreLeaves.boxes` | `Energy.TwoBoxes fam k K C₁` | none |
| `CouplingShift` | `Energy.FamilyEstimates.shift` (in place of `TwoBoxes`, `final_of_lattices`) | `Energy.CouplingShift fam l K C₁` | none |
| `EnergyGrowth` | `Energy.CoreLeaves.growth` | `Energy.EnergyGrowth S` | none |
| `EnergyNonneg` | `Energy.CoreLeaves.sign` | `Energy.EnergyNonneg S` | none |
| `FluxNonneg` | `FamilyClosed.flux` | `Energy.FluxNonneg` | none |
| `AnalyticMoment` | `FamilyClosed.moment` | `Energy.AnalyticMoment` | none |
| `FamilyAnalysis` | `FamilyClosed.analysis` | `Energy.FamilyAnalysis` | none |
| `FluxFormula` | `ProgrammePart.flux` | `Energy.FluxFormula D n` | none |
| `ConservedBeside` | `ProgrammePart.cons` | `Energy.ConservedBeside P n` | none |
| `PointFunctions` | `FieldLeaves.points` | `FieldNodes.PointFunctions P E` | `Energy.Choice P.tr`, `Energy.BoxFlux P n` |
| `Translations` | `FieldLeaves.trans` | `FieldNodes.Translations P E` | none |
| `Rotations` | `FieldLeaves.rot` | `FieldNodes.Rotations P E` | `Energy.Choice P.tr`, `Energy.BoxFlux P n` |
| `Derivatives` | `FieldLeaves.der` | `FieldNodes.Derivatives P E` | none |
| `ReflectionPositivity` | `FieldLeaves.refl` | `FieldNodes.ReflectionPositivity P E` | none |
| `FieldEquations` | `ProgrammePart.equations` | `FieldNodes.FieldEquations P E` | none |
| `WordSpace` | `FieldNodes.ClosedLeaves.space` | `FieldNodes.WordSpace` | none |
| `PoincareAction` | `FieldNodes.ClosedLeaves.poincare` | `FieldNodes.PoincareAction` | none |
| `RealTimeFields` | `FieldNodes.ClosedLeaves.fields` | `FieldNodes.RealTimeFields` | none |
| `CovariantCyclic` | `FieldNodes.ClosedLeaves.covariant` | `FieldNodes.CovariantCyclic` | none |
| `TubeContinuation` | `FieldNodes.ClosedLeaves.tube` | `FieldNodes.TubeContinuation` | none |
| `Swap` | `FieldNodes.ClosedLeaves.swap` | `FieldNodes.Swap` | none |
| `SectorFreeLimit` | `ProgrammePart.sectors` | `FieldNodes.SectorFreeLimit P` | none |
| `FreeLimitLevel` | `ProgrammePart.free` | `FieldNodes.FreeLimitLevel P E` | none |
| `FilledCellsO` | `Ordered.Leaves.filled` | `Ordered.FilledCellsO (o.notes D)` | none |
| `ReflectionPositiveO` | `Ordered.Leaves.reflection` | `Ordered.ReflectionPositiveO (o.notes D)` | none |
| `MassComparisonO` | `Ordered.Leaves.mass` | `Ordered.MassComparisonO o.R o.z (o.notes D)` | none |
| `ManyFieldsO` | `Ordered.Leaves.many` | `Ordered.ManyFieldsO (o.notes D)` | none |
| `SeparatedWordsO` | `Ordered.Leaves.words` | `Ordered.SeparatedWordsO P o.R E` | `Energy.Choice P.tr`, `Energy.BoxFlux P n` |
| `EuclideanWardO` | `Ordered.Leaves.ward` | `Ordered.EuclideanWardO P o.R` | none |
| `WardBesideHalf` | `SmallLattice.ward` (`final_of_small`; gives `WardBeside`, `ConservedBeside` and, with `OuterDecayHalf`, `EuclideanWardO`) | `Ordered.WardBesideHalf P o.R n` | none |
| `OuterDecayHalf` | `SmallLimit.outer` (`final_of_small`) | `Ordered.OuterDecayHalf P o.R n` | none; it asks something only where the vacuum energy is zero |
| `FluxFormulaHalf` | `SmallLattice.flux` (`final_of_small`; gives `FluxFormula`) | `Energy.FluxFormulaHalf D n` | none |
| `LinearDilation` | `SmallClosed.dilation` (`final_of_small`; with `ExpansionBound` and `StressWard` it gives what the root used of `DilationFluxHalf`) | `Flow.LinearDilation` | none |
| `TotalFromCharge` | `SmallClosed.total` (`final_of_small`; with `WardAtRealTime` it gives what the root used of `TotalVariationHalf`) | `Action.TotalFromCharge` | none |
| `ContactBounded` | `ProgrammePart.contact` | `Ordered.ContactBounded D o` | none |
| `SpinTable` | `RingLeaves.spins` | `Ring.SpinTable P` | none |
| `SquareNotClosed` | `RingLeaves.square` | `Ring.SquareNotClosed P` | none |
| `InfinitesimalExact` | `RingLeaves.infinitesimal` | `Ring.InfinitesimalExact P` | none |
| `EuclideanExpansion` | `RingLeaves.euclidean` | `Ring.EuclideanExpansion P` | none |
| `NeutralExact` | `RingLeaves.exact` | `Ring.NeutralExact P` | none |
| `AverageClosed` | `ClosedPart.average` | `Ring.AverageClosed` | none |
| `SeamTranslation` | `FieldLeaves.seam` | `BoundsSplit.SeamTranslation D.raw` | none |
| `JointSmearing` | `VacuaLeaves.smearing` | `Sectors.JointSmearing` | none |
| `ProductsDense` | `VacuaLeaves.dense` | `Sectors.ProductsDense` | none |
| `TubeFunction` | `VacuaLeaves.tube` | `Sectors.TubeFunction` | none |
| `Localization` | `VacuaLeaves.localization` | `Sectors.Localization` | none |
| `ProductsConverge` | `VacuaLeaves.products` | `Sectors.ProductsConverge` | none |
| `FieldAtPoint` | `VacuaLeaves.point` | `Sectors.FieldAtPoint` | none |
| `LimitFormBounded` | `VacuaLeaves.form` | `Sectors.LimitFormBounded` | none |
| `LorentzFixed` | `VacuaLeaves.lorentz` | `Sectors.LorentzFixed` | none |
| `CentralMeasure` | `VacuaLeaves.central` | `Sectors.CentralMeasure` | none |
| `SectorFibres` | `VacuaLeaves.fibres` | `Sectors.SectorFibres` | none |
| `SectorCharges` | `VacuaLeaves.charges` | `Sectors.SectorCharges` | none |
| `SectorVacuum` | `VacuaLeaves.vacuum` | `Sectors.SectorVacuum` | none |
| `WardAtRealTime` | `ClosedPart.wardReal` | `ChargeWitness.WardAtRealTime` | none |
| `TwistedPair` | `XiLeaves.pair` | `Xi.TwistedPair X` | none |
| `PeriodicBound` | `XiLeaves.bound` | `Xi.PeriodicBound X` | none |
| `PeriodicLimits` | `XiLeaves.limits` | `Xi.PeriodicLimits X` | none |
| `NullInP` | `XiLeaves.null` | `Xi.NullInP X` | none |
| `PeriodicLocal` | `XiLeaves.loc` | `Xi.PeriodicLocal X E` | none |
| `SameExpansion` | `XiLeaves.same` | `Xi.SameExpansion X` | none |
| `ConstantPair` | `ClosedPart.constant` | `Xi.ConstantPair` | none |
| `LocalWard` | `ClosedPart.ward` | `Xi.LocalWard` | none |
| `TorusSum` | `ClosedPart.torus` | `Xi.TorusSum` | none |
| `ShellLimit` | `ClosedPart.shell` | `Xi.ShellLimit` | none |
| `ReflectedIntegral` | no hypothesis of a final theorem; it helps to choose `Renorm` (`null_refl`) | `OneMap.ReflectedIntegral tr` | none |
