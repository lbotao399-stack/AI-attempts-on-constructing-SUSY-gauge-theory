# From `SYM` to a gap theorem of this repository

[WardLib/Glue.lean](WardLib/Glue.lean) joins two results already on `main`, pinned at `1959a5d25`: the spacelike two-field chain of `XuGap`
(`ShortRadial`, `SpacelikeInputs`) and `gap_of_current_circles`. Its last theorem, `GlueLemma.gap_of_spacelike_tensors`, has the
conclusion of `gap_of_current_circles` and does not assume `PhysicalCircles`, `CapLift`, `WardLocality` or `StressSystem`.
It compiles with standard axioms only. `OperatorLocality`, `BoundedLocality` and `AmbientNet` occur in no definition its statement uses.
`MultipletChart.gap_of_spacelike_expansion` uses the same chain but assumes `OperatorLocality`.

The premises below are built from `SYM` in `WardProof/`, at upstream's types. The table names the clauses of `SYM` that were planned as sources.
The list after it gives the files.

| Premise | Clauses of `SYM` (or data of `Theory`) it follows from, as planned |
|---|---|
| `JointSpectrum`, `ContinuumSector` | `spectrum`, vacuum clauses, `cyclic`, `rot_poly`, `rot_dim`, `dim_finite` |
| `ContinuumFields` | `field_bound`, `field_star`, `local_even`, `local_odd` |
| `PointMultiplet`, `MultipletChart` | `δR`, `δbR`, the trace equations, `δbJ` |
| `SpinKinematics`, `PointLorentz`, `PointParity` | `charge_lor`, `field_lor`, `rot_poly`, `par` |
| `SpecialTensor` | `curl_exact` with the highest weight condition |
| `PointRotation` | `rotation_trivial` |
| `TensorLaw`, `W.act = B₀.axis diagonalRate` | `rot_poly`, `rot_dim`, `dim_finite` |
| `ChiralProduct` (with v ≠ 0) | `expansion`, `ring` with invariance, `condensate`, `φ_scalar`, `φ_star` |
| `ShortRadial` | `expansion` |
| `SpacelikeInputs` | `expansion`, `ring`, `curl_exact` |
| `weakNormalization` | `stress_charge`, for all fields |
| `pointLabels`, `C.realTests`, `κ ≠ 0` | our choice of field names, tests and normalization |

`ShortRadial` and `SpacelikeInputs` are the largest part.

## Intermediate statements

`GapOfTheory` follows from `Goal`. Each statement is in `WardDag/`, its proof in `WardProof/` under the same name.

| Premise of the gap theorem | Statement |
|---|---|
| spectrum, Lorentz action, fields, sector, multiplet | `SpectrumModel`, `LorentzModel`, `FieldsModel`, `SectorModel`, `MultipletModel`; together `ModelExists` |
| parity, tests, field names | `FrameExists` |
| `PointRotation`, splitting into spin tensors | `RotationAct`, `HookExists` |
| `SpecialTensor`, `TensorLaw` | `SpinTwoTable`, `TensorExists` |
| `ChiralProduct` | `StarRing`, `MeanCoefficient`, `MeanRing`, `ProductExists` |
| `ShortRadial` | `ShortOperator`, `PairDictionary`, `RadialExists` |
| `SpacelikeInputs` | `MeanWardLimit`, `AngularFinite`, `AngularDerivative`, `AngularDescent`, `AngularFrame`, `SheetExists` |
| `weakNormalization` | `StressOrdinary`, `ChargeExists` |
| the gap in our notation | `GapBack` |
| auxiliary, used by several rows | `GroupFacts`, `LorentzCover`, `UnitaryDense`, `ScalarPart`, `LabelProjection`, `RadialRules`, `StarDescent`, `Dictionary` |

Three files of `WardDag/` (`Model`, `Pins`, `Terms`) hold definitions and have no proof file. These proofs use general consequences of
`SYM`, stated in `GoT/Stmt/` and proved in `GoT/Proof/`; `GapOfTheory.lean` puts everything together. The comments in `WardDag/` were written while planning. Paths in them
that begin with `scratch/` or `ward_gap/` are working files that are not published.
