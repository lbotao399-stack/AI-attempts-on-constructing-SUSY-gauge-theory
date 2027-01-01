# DIFF_SUMMARY — `src179` (`TargetWardCalibration` / `packet227` Lean 4.32.0 Verification)

- **Target scope**: 36 uncompiled `.lean` files from `origin/main:n1/research/native_referee_source_packet227_20261231/` (39 total; skipped the 3 already published in PR `#2506` commit `e8e5cee6181cc5de660a0b08ad5dfac4c3384870`: `ActualFreeCliffordRows432`, `ActualFreeChargeRows432`, `ActualFreeWickKernelBind432`).
- **Total closure**: **152** source modules (`36` `TargetWardCalibration.*` + `116` `research/` dependencies) + `Check179.lean` (`36` imports, `311` targets: `298` public theorems + `13` additional exported `def`s from `packet227`'s `#print axioms`).
- **Forbidden-token scan**: `0` code hits (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`) across all `152` `.lean` files. Sole raw comment hit: `research/LatticeGap/Fields.lean:75` English doc comment `/-- The partial derivative in a lattice direction. -/`.
- **Note on `private theorem actual_speed_re`**: Declared `private` in `origin/main:n1/research/native_referee_source_packet227_20261231/ActualEnergyAnalyticRows432.lean` (so `#print axioms` worked only at the bottom of that file). Left `private` verbatim; verified transitively via its public callers in `ActualEnergyAnalyticRows432.lean` inside `Check179.lean`.
- **Note on umbrella trimming** (verbatim declarations preserved; zero fake definitions; zero weakened statements):
  - `research/TargetFreeFlux/Base.lean`: replaced duplicated declarations from `src173` with a 5-line pure re-export of `GoT.Defs`, `LatticeGap.Limit`, `XuGap.ActualU1WilsonFrameU01`, `XuGap.ActualU2ChargeOrientation`, `XuGap.ActualU2SpinReality` so zero duplicate declarations occur alongside `XuGap.*` and `LatticeGap.*`.
  - `research/LatticeGap/{Sectors,Checks/Dim,Checks/Expect}.lean`: replaced umbrella `import LatticeGap.Final` (which pulled in 3,376 modules via `GapOfTheory` / `MassGapBootstrap` / `ChiralRootDescent`, none used by the 36 target modules) with `import LatticeGap.Limit`, pasting verbatim `NoNumber`, `Charges`, `Trajectory.Massless`, `CouplingFamily`, `Trajectory.sub` from `Final.lean` into `Sectors.lean` and dropping unused `sym_of_clauses`.
  - `research/LatticeGap/Root.lean`: dropped unused `import LatticeGap.ValueSquared`, orphan docstring, and unused `existence_with..final_of_nodes`.
  - `research/LatticeDag/CompactDefs.lean`: dropped unused `fixed_of_bounds`/`limit_of_bounds`.
  - `research/LatticeDag/Energy.lean`: retained verbatim core declarations (`ratio`, `energy`, `Choice`, `Choice.sub`, `Boxes`, `CouplingFamily.I`, `BoxLimits`, `LargeDeficits`, `EnergySign`, `RatioVolume`, `FamilyLeaves`) plus verbatim `vac` and `massless` from `LatticeDag/Bounds.lean:687-691`; dropped unused `Bounds`/`Names`/`OneCoupling`/`XiSymmetry`/`Final` imports and downstream theorems.
  - `research/LatticeDag/Energy/Family.lean`, `research/LatticeDag/Split/Partition.lean`, `research/Recon/Proof/Partition.lean`: dropped unused `import LatticeDag.TwistedReal` and/or unused `LatticeDag.BoundsSplit` from `open`.

## Summary Table (modified files)

| File | Origin | Status | +lines / -lines (raw vs origin) |
|---|---|---|---|
| `research/TargetFreeFlux/Base.lean` | `src173/TargetFreeFlux/Base.lean` | modified | +8 / -95 |
| `research/ChargeCalibration/Columns.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Columns.lean` | modified | +0 / -4 |
| `research/ChargeCalibration/Transport.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Transport.lean` | modified | +0 / -6 |
| `research/ChargeCalibration/Gain.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Gain.lean` | modified | +0 / -7 |
| `research/ChargeCalibration/Words.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Words.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/Comparison.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Comparison.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/Panel.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Panel.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/Cell.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Cell.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/FiniteScale.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FiniteScale.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/Adaptive.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Adaptive.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/Enlarge.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Enlarge.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/Contact.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Contact.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/Stress.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stress.lean` | modified | +0 / -4 |
| `research/ChargeCalibration/Tilt.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Tilt.lean` | modified | +1 / -4 |
| `research/ChargeCalibration/Plaquettes.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Plaquettes.lean` | modified | +4 / -8 |
| `research/ChargeCalibration/Insertion.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Insertion.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/Ensembles.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Ensembles.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/LatticeEnergy.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeEnergy.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/Speed.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Speed.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/DivideSpeed.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/DivideSpeed.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/Deficit.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Deficit.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/ActionRows.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/ActionRows.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/Law.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Law.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/BareWord.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/BareWord.lean` | modified | +1 / -8 |
| `research/ChargeCalibration/Stencil.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stencil.lean` | modified | +0 / -5 |
| `research/ChargeCalibration/Measurements.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Measurements.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/LatticeTrace.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeTrace.lean` | modified | +0 / -2 |
| `research/ChargeCalibration/Realization.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Realization.lean` | modified | +0 / -3 |
| `research/ChargeCalibration/Source.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Source.lean` | modified | +1 / -4 |
| `research/ChargeCalibration/Growth.lean` | `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Growth.lean` | modified | +0 / -4 |
| `research/XuGap/ActualFiniteBerezinU01.lean` | `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteBerezinU01.lean` | modified | +0 / -5 |
| `research/XuGap/ActualFiniteSU2OverlapU01.lean` | `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualFiniteSU2OverlapU01.lean` | modified | +0 / -9 |
| `research/XuGap/ActualMicroscopicRowsU01.lean` | `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualMicroscopicRowsU01.lean` | modified | +0 / -10 |
| `research/XuGap/ActualSU2HaarU01.lean` | `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualSU2HaarU01.lean` | modified | +0 / -9 |
| `research/XuGap/ActualU1AdjointAlgebraU01.lean` | `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1AdjointAlgebraU01.lean` | modified | +0 / -17 |
| `research/XuGap/ActualU1AdjointChordU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointChordU01.lean` | modified | +1 / -3 |
| `research/XuGap/ActualU1AdmittedPolarityU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean` | modified | +1 / -6 |
| `research/XuGap/ActualU1BlockShiftU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1BlockShiftU01.lean` | modified | +2 / -10 |
| `research/XuGap/ActualU1FiniteInput.lean` | `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean` | modified | +0 / -6 |
| `research/XuGap/ActualU1FiniteWellDefined.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean` | modified | +10 / -25 |
| `research/XuGap/ActualU1GaugeAdmissionU01.lean` | `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1GaugeAdmissionU01.lean` | modified | +0 / -17 |
| `research/XuGap/ActualU1GaugeContinuityU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeContinuityU01.lean` | modified | +9 / -11 |
| `research/XuGap/ActualU1MatrixSpectralU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1MatrixSpectralU01.lean` | modified | +9 / -13 |
| `research/XuGap/ActualU1PolarityConvergenceU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolarityConvergenceU01.lean` | modified | +5 / -13 |
| `research/XuGap/ActualU1PolaritySpectralU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean` | modified | +1 / -12 |
| `research/XuGap/ActualU1SignScalarU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SignScalarU01.lean` | modified | +1 / -9 |
| `research/XuGap/ActualU1SourceWellDefinedU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SourceWellDefinedU01.lean` | modified | +31 / -41 |
| `research/XuGap/ActualU1WilsonFrameU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonFrameU01.lean` | modified | +2 / -36 |
| `research/XuGap/ActualU1WilsonGapAlgebraU01.lean` | `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonGapAlgebraU01.lean` | modified | +1 / -39 |
| `research/XuGap/ActualU2APShiftPower.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2APShiftPower.lean` | modified | +8 / -16 |
| `research/XuGap/ActualU2AdmittedSkew.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2AdmittedSkew.lean` | modified | +2 / -8 |
| `research/XuGap/ActualU2ChargeOrientation.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2ChargeOrientation.lean` | modified | +0 / -15 |
| `research/XuGap/ActualU2DenominatorBridge.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2DenominatorBridge.lean` | modified | +0 / -2 |
| `research/XuGap/ActualU2EndpointBridge.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2EndpointBridge.lean` | modified | +1 / -4 |
| `research/XuGap/ActualU2FlatInvertibility.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatInvertibility.lean` | modified | +1 / -6 |
| `research/XuGap/ActualU2FlatKinetic.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatKinetic.lean` | modified | +4 / -19 |
| `research/XuGap/ActualU2GWAlgebra.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GWAlgebra.lean` | modified | +1 / -9 |
| `research/XuGap/ActualU2GaugeMass.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GaugeMass.lean` | modified | +1 / -8 |
| `research/XuGap/ActualU2JDet.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2JDet.lean` | modified | +3 / -9 |
| `research/XuGap/ActualU2OriginalDenominator.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean` | modified | +0 / -7 |
| `research/XuGap/ActualU2PairPfStandard.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PairPfStandard.lean` | modified | +0 / -5 |
| `research/XuGap/ActualU2PfaffianBinomial.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianBinomial.lean` | modified | +1 / -6 |
| `research/XuGap/ActualU2PfaffianCongruence.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianCongruence.lean` | modified | +0 / -6 |
| `research/XuGap/ActualU2PfaffianReal.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianReal.lean` | modified | +0 / -3 |
| `research/XuGap/ActualU2SpinReality.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2SpinReality.lean` | modified | +1 / -23 |
| `research/XuGap/ActualU2VacuumSign.lean` | `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2VacuumSign.lean` | modified | +1 / -19 |
| `research/XuGap/OriginalU05ActualDeficitRatio851.lean` | `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ActualDeficitRatio851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05AdaptiveCalibration851.lean` | `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveCalibration851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05AdaptiveLevel851.lean` | `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveLevel851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05AdaptiveNormalization851.lean` | `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveNormalization851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05CurrentFluxTrace851.lean` | `origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05CurrentFluxTrace851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05PeriodicComplement851.lean` | `origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05PeriodicComplement851.lean` | modified | +0 / -1 |
| `research/XuGap/OriginalU05ShrinkCell851.lean` | `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ShrinkCell851.lean` | modified | +0 / -1 |
| `research/LatticeGap/Fields.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean` | modified | +3 / -1 |
| `research/LatticeGap/Limit.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean` | modified | +1 / -1 |
| `research/LatticeGap/Sectors.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean` | modified | +51 / -16 |
| `research/LatticeGap/Checks/Dim.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Dim.lean` | modified | +5 / -2 |
| `research/LatticeGap/Checks/Expect.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Expect.lean` | modified | +4 / -5 |
| `research/LatticeGap/Root.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Root.lean` | modified | +4 / -118 |
| `research/LatticeGap/Xi/Ensemble.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean` | modified | +2 / -0 |
| `research/LatticeGap/Xi/Nodes.lean` | `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean` | modified | +1 / -1 |
| `research/LatticeDag/CompactDefs.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/CompactDefs.lean` | modified | +0 / -12 |
| `research/LatticeDag/Compact.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Compact.lean` | modified | +13 / -10 |
| `research/LatticeDag/Exchange.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Exchange.lean` | modified | +9 / -13 |
| `research/LatticeDag/PeriodicAlgebra.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/PeriodicAlgebra.lean` | modified | +23 / -18 |
| `research/LatticeDag/Split/Partition.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean` | modified | +1 / -4 |
| `research/LatticeDag/Energy.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy.lean` | modified | +9 / -341 |
| `research/LatticeDag/Energy/Family.lean` | `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean` | modified | +1 / -2 |
| `research/Recon/Proof/Partition.lean` | `origin/main:n1/research/reconstruction_leaves_20261230/Recon/Proof/Partition.lean` | modified | +4 / -5 |
| `TargetWardCalibration/ActualAnalyticCoefficientLite.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualAnalyticCoefficientLite.lean` | modified | +10 / -14 |
| `TargetWardCalibration/ActualAvailable432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualAvailable432.lean` | modified | +4 / -6 |
| `TargetWardCalibration/ActualCalibrationBumps432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationBumps432.lean` | modified | +28 / -23 |
| `TargetWardCalibration/ActualCalibrationRawRoster432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationRawRoster432.lean` | modified | +11 / -13 |
| `TargetWardCalibration/ActualCauchyCoefficient432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCauchyCoefficient432.lean` | modified | +3 / -7 |
| `TargetWardCalibration/ActualCellPrice432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCellPrice432.lean` | modified | +7 / -9 |
| `TargetWardCalibration/ActualChargeTwoReference432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualChargeTwoReference432.lean` | modified | +3 / -6 |
| `TargetWardCalibration/ActualConnectedParity432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualConnectedParity432.lean` | modified | +2 / -5 |
| `TargetWardCalibration/ActualCurrentWardRead432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCurrentWardRead432.lean` | modified | +9 / -18 |
| `TargetWardCalibration/ActualEnergyAnalyticRows432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualEnergyAnalyticRows432.lean` | modified | +19 / -26 |
| `TargetWardCalibration/ActualExperiment432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualExperiment432.lean` | modified | +2 / -7 |
| `TargetWardCalibration/ActualFixedHistorySelection432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFixedHistorySelection432.lean` | modified | +7 / -11 |
| `TargetWardCalibration/ActualFreeSmear432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeSmear432.lean` | modified | +17 / -19 |
| `TargetWardCalibration/ActualFreeWords432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeWords432.lean` | modified | +6 / -9 |
| `TargetWardCalibration/ActualGrowthDenseExtension432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualGrowthDenseExtension432.lean` | modified | +4 / -6 |
| `TargetWardCalibration/ActualMassContact432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualMassContact432.lean` | modified | +10 / -12 |
| `TargetWardCalibration/ActualPhysicalWardColumns432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardColumns432.lean` | modified | +14 / -14 |
| `TargetWardCalibration/ActualPhysicalWardResidual432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardResidual432.lean` | modified | +30 / -28 |
| `TargetWardCalibration/ActualQReferenceBounds432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceBounds432.lean` | modified | +5 / -9 |
| `TargetWardCalibration/ActualQReferenceLift432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceLift432.lean` | modified | +30 / -32 |
| `TargetWardCalibration/ActualRestrictedCurrent432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualRestrictedCurrent432.lean` | modified | +22 / -21 |
| `TargetWardCalibration/ActualRootedScalarExtraction432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualRootedScalarExtraction432.lean` | modified | +3 / -7 |
| `TargetWardCalibration/ActualScalarPanel432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualScalarPanel432.lean` | modified | +9 / -10 |
| `TargetWardCalibration/ActualSelectedCalibration432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCalibration432.lean` | modified | +10 / -12 |
| `TargetWardCalibration/ActualSelectedColumns432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedColumns432.lean` | modified | +18 / -19 |
| `TargetWardCalibration/ActualSelectedCurrent432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCurrent432.lean` | modified | +22 / -24 |
| `TargetWardCalibration/ActualSelectedExperiment432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedExperiment432.lean` | modified | +10 / -11 |
| `TargetWardCalibration/ActualSeparatedDiagonal432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedDiagonal432.lean` | modified | +3 / -7 |
| `TargetWardCalibration/ActualSeparatedRGSweep432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedRGSweep432.lean` | modified | +18 / -16 |
| `TargetWardCalibration/ActualShortResidualRows432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualShortResidualRows432.lean` | modified | +9 / -11 |
| `TargetWardCalibration/ActualSmallCellGeometry432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSmallCellGeometry432.lean` | modified | +7 / -13 |
| `TargetWardCalibration/ActualSourceRestriction432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSourceRestriction432.lean` | modified | +62 / -18 |
| `TargetWardCalibration/ActualStressStencil432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualStressStencil432.lean` | modified | +31 / -21 |
| `TargetWardCalibration/ActualTraceRecentering432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualTraceRecentering432.lean` | modified | +10 / -14 |
| `TargetWardCalibration/ActualUniformColumnChain432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformColumnChain432.lean` | modified | +8 / -8 |
| `TargetWardCalibration/ActualUniformPanelCosts432.lean` | `origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformPanelCosts432.lean` | modified | +8 / -11 |

- Unchanged verbatim files: **27**
- Modified `TargetWardCalibration/` files: **36** (all 36 have at minimum stripped trailing `#print axioms` and/or `TargetWardCalibration.` import prefixes, plus minimal Lean 4.32 fixes)
- Modified `research/` files: **89**
- Missing origin lookups: **0**

## Verbatim Unified Diffs — `TargetWardCalibration/` (36 files)

### `TargetWardCalibration/ActualAnalyticCoefficientLite.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualAnalyticCoefficientLite.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualAnalyticCoefficientLite.lean
+++ b/src179/TargetWardCalibration/ActualAnalyticCoefficientLite.lean
@@ -50,10 +50,13 @@
   have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
   have h₀ := summable_geometric_of_norm_lt_one hnorm
-  convert (h₁.add h₀).mul_left M using 1
-  funext m
-  ring
+  have heq : (fun m : ℕ => M * (↑m ^ 1 * q ^ m + q ^ m)) =
+      fun m : ℕ => M * (m + 1 : ℝ) * q ^ m := by
+    funext m
+    ring
+  rw [← heq]
+  exact (h₁.add h₀).mul_left M
 
 private theorem bound_power {b : ℕ → ℂ} {M q : ℝ} {z : ℂ}
-    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
+    (hM : 0 ≤ M) (_hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
     (m : ℕ) : ‖b m * z^m‖ ≤ M * q^m := by
   rw [norm_mul,norm_pow]
@@ -61,5 +64,5 @@
 
 private theorem bound_derivative {b : ℕ → ℂ} {M q : ℝ} {z : ℂ}
-    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
+    (hM : 0 ≤ M) (_hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
     (m : ℕ) : ‖((m+1:ℕ):ℂ) * b (m+1) * z^m‖ ≤ M * (m+1:ℝ) * q^m := by
   rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
@@ -93,5 +96,5 @@
   continuousOn_tsum (fun m => (continuous_const.mul (continuous_id.pow m)).continuousOn)
     (geometric_bound (M := M) hq0 hq)
-    (fun m z hz => bound_power hM hq0 hb hz m)
+    (fun m _z hz => bound_power hM hq0 hb hz m)
 
 theorem derivative_continuousOn (b : ℕ → ℂ) {M q : ℝ}
@@ -100,13 +103,6 @@
   continuousOn_tsum (fun m => (continuous_const.mul (continuous_id.pow m)).continuousOn)
     (derivative_bound (M := M) hq0 hq)
-    (fun m z hz => bound_derivative hM hq0 hb hz m)
+    (fun m _z hz => bound_derivative hM hq0 hb hz m)
 
 end ActualAnalyticCoefficientLite
 
-#print axioms ActualAnalyticCoefficientLite.common_coefficients
-#print axioms ActualAnalyticCoefficientLite.geometric_bound
-#print axioms ActualAnalyticCoefficientLite.derivative_bound
-#print axioms ActualAnalyticCoefficientLite.power_limit
-#print axioms ActualAnalyticCoefficientLite.derivative_limit
-#print axioms ActualAnalyticCoefficientLite.power_continuousOn
-#print axioms ActualAnalyticCoefficientLite.derivative_continuousOn
```

### `TargetWardCalibration/ActualAvailable432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualAvailable432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualAvailable432.lean
+++ b/src179/TargetWardCalibration/ActualAvailable432.lean
@@ -1,5 +1,5 @@
-import ActualGrowthDenseExtension432
-import ActualTraceRecentering432
-import ActualScalarPanel432
+import TargetWardCalibration.ActualGrowthDenseExtension432
+import TargetWardCalibration.ActualTraceRecentering432
+import TargetWardCalibration.ActualScalarPanel432
 
 /-! Full actual source interface for the original U05 cell. All
@@ -61,5 +61,5 @@
     (dense : GoodApproaches (fam := fam) E) (cont : LocalLimitContinuation S) :
     EnergyGrowth S := by
-  apply energyGrowth_from_good_couplings hn hb hv _ dense cont
+  apply energyGrowth_from_good_couplings (M := M) (ν := ν) hn hb hv _ dense cont
   intro k
   obtain ⟨d,F,hν,H⟩ := src k
@@ -69,4 +69,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.availableOn_of_actual
-#print axioms ChargeCalibration.actual_energyGrowth
```

### `TargetWardCalibration/ActualCalibrationBumps432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationBumps432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationBumps432.lean
+++ b/src179/TargetWardCalibration/ActualCalibrationBumps432.lean
@@ -1,3 +1,3 @@
-import ActualFreeWords432
+import TargetWardCalibration.ActualFreeWords432
 import Mathlib.Analysis.Calculus.BumpFunction.Normed
 
@@ -71,8 +71,9 @@
   intro hin
   have heq : (plateauBumpTest b : E4 → ℂ) =ᶠ[𝓝 x] (fun _ => 1) :=
-    (isOpen_ball.mem_nhds hin).mono fun _ hy => plateauBumpTest_one b hy
+    Filter.eventually_of_mem (isOpen_ball.mem_nhds hin) fun _ hy => plateauBumpTest_one b hy
   have hd := heq.fderiv_eq (𝕜 := ℝ)
   apply hx
-  rw [hd,fderiv_const,ContinuousLinearMap.zero_apply]
+  dsimp only
+  rw [hd,fderiv_const_apply,zero_apply]
 
 /-- Concrete relative geometry in base coordinates:
@@ -87,8 +88,8 @@
 
 theorem calibrationCenter_coord : calibrationCenter 0 = 10 := by
-  simp [calibrationCenter,EuclideanSpace.single_apply]
+  simp [calibrationCenter]
 
 theorem calibrationCenter_norm : ‖calibrationCenter‖ = 10 := by
-  simp [calibrationCenter,EuclideanSpace.norm_single]
+  simp [calibrationCenter]
 
 /-- Positive gap 8 and upper distance 12 follow from these actual
@@ -111,5 +112,5 @@
       _ ≤ ‖x-calibrationCenter‖+‖calibrationCenter-y‖ := norm_add_le _ _
       _ ≤ ‖x-calibrationCenter‖+(‖calibrationCenter‖+‖y‖) := by
-        exact add_le_add_left (norm_sub_le _ _) _
+        exact add_le_add le_rfl (norm_sub_le _ _)
       _ ≤ 12 := by rw [calibrationCenter_norm]; linarith
 
@@ -117,5 +118,5 @@
   g := normalizedBumpTest calibrationG
   gp := normalizedBumpTest calibrationGP
-  compact := by constructor <;> rw [HasCompactSupport,normalizedBumpTest_support] <;> exact isCompact_closedBall
+  compact := by constructor <;> rw [HasCompactSupport,normalizedBumpTest_support] <;> exact isCompact_closedBall _ _
   real_g := by intro x; simp [normalizedBumpTest_apply]
   real_gp := by intro x; simp [normalizedBumpTest_apply]
@@ -162,5 +163,5 @@
 theorem ordinary_profile_apply (μ : Fin 4) (g : Test) (x : E4) :
     profile [μ] g x = fderiv ℝ (g : E4 → ℂ) x (EuclideanSpace.single (μ+1) 1) := by
-  simp [profile,SchwartzMap.pderivCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
+  simp [profile,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
 
 theorem ordinary_profile_support (μ : Fin 4) (g : Test) :
@@ -188,6 +189,5 @@
   | dg μ =>
     simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
-    rw [← normalizedBumpTest_support calibrationG]
-    exact ordinary_profile_support μ _
+    exact (ordinary_profile_support μ _).trans (by rw [normalizedBumpTest_support]; simp [calibrationG])
   | df μ =>
     simp only [standardProfiles,ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,standardZone]
@@ -211,10 +211,10 @@
 theorem standardZone_compact (p : CalibrationProfile) : IsCompact (standardZone p) := by
   cases p <;> simp only [standardZone,radialBand] <;>
-    first | exact isCompact_closedBall |
-      exact isCompact_closedBall.inter_right isOpen_ball.isClosed_compl
+    first | exact isCompact_closedBall _ _ |
+      exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
 
 theorem standard_read_compact (p : CalibrationProfile) :
     HasCompactSupport (standardProfiles.read 1 p) :=
-  (standardZone_compact p).of_isClosed_subset isClosed_tsupport (standard_zone_support p)
+  (standardZone_compact p).of_isClosed_subset (isClosed_tsupport _) (standard_zone_support p)
 
 theorem center_gp_disjoint :
@@ -311,8 +311,8 @@
     map_add' := fun x y => smul_add _ _ _
     map_smul' := by intro r x; simp [smul_smul,mul_comm]
-    left_inv := by intro x; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
-    right_inv := by intro x; rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] }
-  continuous_toFun := continuous_const.smul continuous_id
-  continuous_invFun := continuous_const.smul continuous_id
+    left_inv := by intro x; dsimp only; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
+    right_inv := by intro x; dsimp only; rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] }
+  continuous_toFun := continuous_const_smul a⁻¹
+  continuous_invFun := continuous_const_smul a
 
 def scaleTest (a : ℝ) (ha : 0 < a) (f : Test) : Test :=
@@ -320,5 +320,6 @@
 
 theorem scaleTest_apply (a : ℝ) (ha : 0 < a) (f : Test) (x : E4) :
-    scaleTest a ha f x = f (a⁻¹ • x) := rfl
+    scaleTest a ha f x = f (a⁻¹ • x) := by
+  simp [scaleTest,scaleEquiv]
 
 theorem scaleTest_support (a : ℝ) (ha : 0 < a) (f : Test) :
@@ -360,9 +361,11 @@
     (scaledProfiles base a ha).scaledFrom base a := by
   intro x
-  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
+  exact ⟨scaleTest_apply a ha _ x,scaleTest_apply a ha _ x,scaleTest_apply a ha _ x,
+    scaleTest_apply a ha _ x,scaleTest_apply a ha _ x⟩
 
 theorem scaledOrdinaryProfile (a : ℝ) (ha : 0 < a) (f : Test) (μ : Fin 4) :
     (a:ℂ) • profile [μ] (scaleTest a ha f) = scaleTest a ha (profile [μ] f) := by
   ext x
+  rw [scaleTest_apply]
   exact stripped_derivative_dilation a ha f (scaleTest a ha f)
     (scaleTest_apply a ha f) μ x
@@ -374,5 +377,10 @@
     (p : CalibrationProfile) :
     (scaledProfiles base a ha).read a p = scaleTest a ha (base.read 1 p) := by
-  cases p <;> simp [scaledProfiles,ActualCalibrationProfiles.read,scaledOrdinaryProfile]
+  have hreal (f : Test) (μ : Fin 4) :
+      a • profile [μ] (scaleTest a ha f) = scaleTest a ha (profile [μ] f) := by
+    ext x
+    have h := congrFun (congrArg DFunLike.coe (scaledOrdinaryProfile a ha f μ)) x
+    simpa [Complex.real_smul] using h
+  cases p <;> simp [scaledProfiles,ActualCalibrationProfiles.read,hreal]
 
 theorem scaledFreeCalibration_separated (base : ActualFreeCalibration)
@@ -390,5 +398,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.plateauDerivative_support
-#print axioms ChargeCalibration.calibration_pair_geometry
-#print axioms ChargeCalibration.standardFreePair
```

### `TargetWardCalibration/ActualCalibrationRawRoster432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationRawRoster432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualCalibrationRawRoster432.lean
+++ b/src179/TargetWardCalibration/ActualCalibrationRawRoster432.lean
@@ -1,3 +1,3 @@
-import ActualStressStencil432
+import TargetWardCalibration.ActualStressStencil432
 import ChargeCalibration.FrameChange
 import ChargeCalibration.Panel
@@ -137,10 +137,10 @@
     ∀ s ∈ divergenceWord k μ, s.label ∈ polyDim 7 := by
   intro s hs
-  simp only [divergenceWord,List.mem_cons,List.mem_singleton] at hs
+  simp only [divergenceWord,List.mem_cons,List.mem_nil_iff,or_false] at hs
   rcases hs with rfl|rfl
   · exact rawCurrent_dim _ _ _
   · exact rawT_dim _ _
 
-theorem nested_dimensions (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
+theorem nested_dimensions (k l : CurrentKind) (ν μ : Fin 4) (_second : Bool) :
     (rawCurrent k ν 3 ∈ polyDim 7) ∧ (rawCurrent l μ 0 ∈ polyDim 7) ∧
       (rawB 0 1 ∈ polyDim 6) ∧ (rawB 2 3 ∈ polyDim 6) :=
@@ -149,9 +149,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.rawB_dim
-#print axioms ChargeCalibration.rawT_dim
-#print axioms ChargeCalibration.rawS_dim
-#print axioms ChargeCalibration.divergence_dimensions
-#print axioms ChargeCalibration.nested_dimensions
 
 namespace ChargeCalibration
@@ -196,8 +191,10 @@
     templateValue (divTemplate k) read = yDivergence read k := by
   simp [templateValue,divTemplate,readSum,yDivergence,Function.comp_apply]
+  rfl
 
 theorem zTemplate_read (read : CalibrationWord → ℂ) :
     templateValue zTemplate read = yZ read := by
-  simp [templateValue,zTemplate,readSum,yZ,Function.comp_apply,neg_mul,Finset.sum_neg_distrib]
+  simp [templateValue,zTemplate,readSum,yZ,Function.comp_apply]
+  rfl
 
 theorem nestedTemplate_read (k l : CurrentKind) (read : CalibrationWord → ℂ) :
@@ -244,6 +241,9 @@
 structure ActualRawPanel (p : Frame) (b : Free)
     (L : ℝ) (q : ℕ) (W C₀ ε : ℝ) where
-  observed partition wick : CalibrationWord → ℂ
-  price remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
+  observed : CalibrationWord → ℂ
+  partition : CalibrationWord → ℂ
+  wick : CalibrationWord → ℂ
+  price : (r : ReadKind) → Fin (readTemplate r).n → ℝ
+  remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
   free : rawReadings wick = freeValues b
   bounds : ∀ r, Estimates (templateExpansion r observed partition wick (price r) (remainder r))
@@ -266,4 +266,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.raw_template_read
-#print axioms ChargeCalibration.panel_of_actual_raw
```

### `TargetWardCalibration/ActualCauchyCoefficient432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCauchyCoefficient432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualCauchyCoefficient432.lean
+++ b/src179/TargetWardCalibration/ActualCauchyCoefficient432.lean
@@ -1,3 +1,3 @@
-import ActualAnalyticCoefficientLite
+import TargetWardCalibration.ActualAnalyticCoefficientLite
 import Mathlib.Analysis.Complex.Liouville
 import Mathlib.Analysis.Complex.TaylorSeries
@@ -35,5 +35,5 @@
       mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hfac.le)) hp.le
-    _ = M := by field_simp [hρ.ne', hfac.ne'] <;> ring
+    _ = M := by field_simp [hρ.ne', hfac.ne']
 
 /-- Physical value read from the same scaled coefficients. -/
@@ -47,5 +47,5 @@
   rw [sub_zero, div_pow]
   have hp : (ρ:ℂ)^m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne')
-  field_simp [hp] <;> ring
+  field_simp [hp]
 
 /-- Derivative bounded on the smaller concentric disk by midpoint
@@ -106,6 +106,2 @@
 end ActualCauchyCoefficient432
 
-#print axioms ActualCauchyCoefficient432.coeff_bound
-#print axioms ActualCauchyCoefficient432.read_value
-#print axioms ActualCauchyCoefficient432.derivative_small_disk
-#print axioms ActualCauchyCoefficient432.common_analytic_values
```

### `TargetWardCalibration/ActualCellPrice432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCellPrice432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualCellPrice432.lean
+++ b/src179/TargetWardCalibration/ActualCellPrice432.lean
@@ -1,4 +1,4 @@
-import ActualShortResidualRows432
-import ActualSelectedExperiment432
+import TargetWardCalibration.ActualShortResidualRows432
+import TargetWardCalibration.ActualSelectedExperiment432
 
 /-! Literal original Vacuum(20) is already a bound on the full
@@ -14,9 +14,9 @@
 theorem short_price_at_zero {L : ℝ} (hL : 1<L) (p : ℕ → ℝ)
     (hp : ∀ q, 0 ≤ p q)
-    (src : ∀ ε>0, ∃ C>0, ∀ s q, q≤s →
+    (src : ∀ ε > 0, ∃ C > 0, ∀ s q, q ≤ s →
       p s ≤ C*p q*L^(ε*((s-q:ℕ):ℝ))) :
-    ∃ C≥0, ∀ q, p q≤C*(L^(2/5:ℝ))^q := by
+    ∃ C ≥ 0, ∀ q, p q ≤ C*(L^(2/5:ℝ))^q := by
   obtain ⟨C,hC,H⟩ := src (2/5) (by norm_num)
-  refine ⟨C*p 0,by positivity,?_⟩
+  refine ⟨C*p 0,mul_nonneg hC.le (hp 0),?_⟩
   intro q
   have h := H q 0 (Nat.zero_le q)
@@ -30,10 +30,10 @@
 theorem cell_price_from_direct_vacuum (L W C : ℝ) (hL : 1<L)
     (hW : 0≤W) (hC : 0≤C) (p : ℕ → ℝ) (hp : ∀ q, 0≤p q)
-    (src : ∀ ε>0, ∃ E>0, ∀ s q, q≤s →
+    (src : ∀ ε > 0, ∃ E > 0, ∀ s q, q ≤ s →
       p s ≤ E*p q*L^(ε*((s-q:ℕ):ℝ)))
     (observed partition : ℕ → CalibrationWord → ℂ)
     (cell20 : ∀ q w, admittedWord w →
       ‖observed q w-partition q w‖≤C*p q*W/decay L q) :
-    ∃ P≥0, ∀ q w, admittedWord w →
+    ∃ P ≥ 0, ∀ q w, admittedWord w →
       ‖observed q w-partition q w‖≤P*(L^(2/5:ℝ))^q*W/decay L q := by
   obtain ⟨E,hE,H⟩ := short_price_at_zero hL p hp src
@@ -51,4 +51,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.short_price_at_zero
-#print axioms ChargeCalibration.cell_price_from_direct_vacuum
```

### `TargetWardCalibration/ActualChargeTwoReference432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualChargeTwoReference432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualChargeTwoReference432.lean
+++ b/src179/TargetWardCalibration/ActualChargeTwoReference432.lean
@@ -1,3 +1,3 @@
-import ActualQReferenceLift432
+import TargetWardCalibration.ActualQReferenceLift432
 import Mathlib.Tactic
 
@@ -97,7 +97,8 @@
   | zero => simpa [orderedInverseEquiv] using htx
   | succ d ih =>
-    simp only [orderedInverseEquiv,LinearEquiv.symm_trans,LinearEquiv.trans_apply]
+    simp only [orderedInverseEquiv,LinearEquiv.trans_symm,LinearEquiv.trans_apply]
     apply ih
     rw [readingChargeTwo_iff] at htx ⊢
+    change readingChiral C ((C.inverse6 (r + d)).symm x) = -(C.inverse6 (r + d)).symm x
     rw [forward_chiral C H,htx,map_neg]
 
@@ -137,6 +138,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.chargeTwo_decompose
-#print axioms ChargeCalibration.forward_chiral
-#print axioms ChargeCalibration.fixed_reference_charge_two_expansion
-#print axioms ChargeCalibration.two_scalar_ward_transport
```

### `TargetWardCalibration/ActualConnectedParity432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualConnectedParity432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualConnectedParity432.lean
+++ b/src179/TargetWardCalibration/ActualConnectedParity432.lean
@@ -1,3 +1,3 @@
-import ActualSourceRestriction432
+import TargetWardCalibration.ActualSourceRestriction432
 
 /-! Literal parity bookkeeping of original finite connected source
@@ -15,5 +15,5 @@
   (w[j]?.map fun s => s.tag.odd).getD false
 def labelCount (w : CalibrationWord) (B : Finset ℕ) : ℕ :=
-  (B.filter (labelOdd w)).card
+  (B.filter fun j => labelOdd w j = true).card
 
 theorem labelCount_disjoint_union (w : CalibrationWord) {B C : Finset ℕ}
@@ -84,5 +84,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.labelCount_disjoint_union
-#print axioms ChargeCalibration.obsDegree_pairs
-#print axioms ChargeCalibration.odd_record_no_scalar
```

### `TargetWardCalibration/ActualCurrentWardRead432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualCurrentWardRead432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualCurrentWardRead432.lean
+++ b/src179/TargetWardCalibration/ActualCurrentWardRead432.lean
@@ -1,3 +1,3 @@
-import ActualRestrictedCurrent432
+import TargetWardCalibration.ActualRestrictedCurrent432
 import XuGap.ActualFiniteBerezinU01
 import LatticeGap.Checks.Expect
@@ -88,5 +88,5 @@
   unfold expect
   have hz : (fun U => (gaugeDensity (tr.β i N) U : ℂ) *
-    berezin U (tr.m i N) (qRefSlotSmear tr i N q C t h profiles ⟨.current k μ α,p⟩)) =
+    berezin U (tr.m i N) (qRefSlotSmear tr i N q C t h profiles ⟨.current k μ α,p⟩ U)) =
     fun _ => 0 := by
     funext U
@@ -103,10 +103,7 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.actual_current_same_raw
-#print axioms ChargeCalibration.fieldWord_one_zero_actual
-#print axioms ChargeCalibration.qRefCurrent_mean_zero
-
-namespace ChargeCalibration
-open LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01
+
+namespace ChargeCalibration
+open LatticeGap LatticeDag GoT XuGap.ActualFiniteSU2OverlapU01
 open MeasureTheory Filter Topology
 open scoped BigOperators ComplexConjugate
@@ -142,5 +139,5 @@
     change (qRefSlotField tr i N q C t h profiles s *
       (fun U => (w.map (fun s => qRefSlotField tr i N q C t h profiles s U)).prod)) ∈ _
-    exact Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _) ih
+    exact Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _) ih
 
 /-- Literal two-current raw expansion in the full reference row. -/
@@ -180,5 +177,6 @@
   have he : (c • A+d • B)*(e • C+f • D)*Z =
       (c*e) • AC+(c*f) • AD+(d*e) • BC+(d*f) • BD := by
-    simp only [AC,AD,BC,BD,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
+    simp only [AC,AD,BC,BD,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul]
+    simp only [mul_comm e c,mul_comm f c,mul_comm e d,mul_comm f d]
     abel
   rw [he]
@@ -194,7 +192,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.qRefSlotField_good_actual
-#print axioms ChargeCalibration.qRefPhysical_raw_expand
-#print axioms ChargeCalibration.expect_two_current_expand
 
 namespace ChargeCalibration
@@ -217,5 +212,5 @@
       atTop (𝓝 (getReading r (rawReadings Q.observed))) := by
   simp only [finiteReadings, ← raw_template_read, templateValue, readSum, Function.comp_apply]
-  exact tendsto_finset_sum _ (fun p _ => tendsto_const_nhds.mul (Q.limits r p))
+  exact tendsto_finsetSum _ (fun p _ => tendsto_const_nhds.mul (Q.limits r p))
 
 /-- Fixed-reference residual form of the actual conservation and
@@ -272,6 +267,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.finiteReadings_tendsto
-#print axioms ChargeCalibration.ward_of_actual_read
 
 namespace ChargeCalibration
@@ -389,4 +382,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.column_flux
-#print axioms ChargeCalibration.ward_of_actual_columns
```

### `TargetWardCalibration/ActualEnergyAnalyticRows432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualEnergyAnalyticRows432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualEnergyAnalyticRows432.lean
+++ b/src179/TargetWardCalibration/ActualEnergyAnalyticRows432.lean
@@ -1,5 +1,5 @@
 import ChargeCalibration.Realization
-import ActualGrowthDenseExtension432
-import ActualCauchyCoefficient432
+import TargetWardCalibration.ActualGrowthDenseExtension432
+import TargetWardCalibration.ActualCauchyCoefficient432
 import Mathlib.Tactic.FinCases
 
@@ -29,6 +29,6 @@
         (deriv (S.F i N) (δ:ℂ)).re / (S.F i N δ).re) /
         (deriv (S.b i N) (δ:ℂ)).re) / (S.L i)^4 := by
-  obtain ⟨_, hsz⟩ := hsize
-  obtain ⟨_, hbc⟩ := hcar
+  have ⟨_, hsz⟩ := hsize
+  have ⟨_, hbc⟩ := hcar
   have hm := on_disk S (Ioo_subset_Icc_self hδ)
   have hF := (((hsz i N).1.differentiableAt
@@ -42,5 +42,5 @@
   have hbD := (((hbc i N).1.differentiableAt
     (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex)
-  have hbeta : (fun t => (fam.tr t).β i N) =ᶠ [𝓝 δ] (fun t:ℝ => (S.b i N t).re) := by
+  have hbeta : (fun t => (fam.tr t).β i N) =ᶠ[𝓝 δ] (fun t:ℝ => (S.b i N t).re) := by
     filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
     rw [S.b_eq i N t ht,Complex.ofReal_re]
@@ -51,5 +51,5 @@
   let n := (fam.tr δ).size i N
   letI : NeZero n := inferInstanceAs (NeZero ((fam.tr δ).size i N))
-  have hsame : (fun t : ℝ => ratio n ((fam.tr t).β i N)) =ᶠ [𝓝 δ]
+  have hsame : (fun t : ℝ => ratio n ((fam.tr t).β i N)) =ᶠ[𝓝 δ]
       (fun t : ℝ => (S.FP i N t).re / (S.F i N t).re) := by
     filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
@@ -75,9 +75,7 @@
   have hV : S.L i ≠ 0 := (side_pos fam.lo i).ne'
   field_simp [hA.ne', hP, hvne, hV, Real.pi_ne_zero]
-  <;> ring
-
-end ChargeCalibration
-
-#print axioms ChargeCalibration.actual_energy_analytic_rows
+
+end ChargeCalibration
+
 
 namespace ChargeCalibration
@@ -139,5 +137,5 @@
   obtain ⟨j,hj,G,hGC,hG⟩ :=
     ActualCauchyCoefficient432.common_analytic_values f (fun _ => C) (S.R/2) (S.R/4) (3/4)
-      (by positivity) (by linarith [S.pos]) (by norm_num) (by norm_num)
+      (by linarith [S.pos] : 0 < S.R/4) (by linarith [S.pos]) (by norm_num) (by norm_num)
       (fun _ => hC) hfd hfb
   let L : Fin 5 → ℝ → ℝ := fun t x => (G t x).re
@@ -145,7 +143,7 @@
     intro δ hδ
     simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,
-      abs_of_nonneg (S.lo.trans hδ.1.le),abs_of_pos (by positivity : 0 < S.R/4)]
-    apply (div_lt_iff₀ (by positivity : 0 < S.R/4)).mpr
-    linarith [S.hi,S.pos]
+      abs_of_nonneg (S.lo.trans hδ.1.le),abs_of_pos S.pos,abs_of_pos (by norm_num : (0:ℝ) < 4)]
+    apply (div_lt_iff₀ (by linarith [S.pos] : 0 < S.R/4)).mpr
+    linarith [hδ.2,S.hi,S.pos]
   refine ⟨j,hj,L,?_,?_⟩
   · intro t δ hδ
@@ -161,5 +159,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.actual_roster_selection
 
 namespace ChargeCalibration
@@ -169,8 +166,8 @@
     (hcar : CouplingRate S) {δ : ℝ} (hδ : δ ∈ Ioo fam.lo fam.hi) (i N : ℕ) :
     speed fam δ i N = (deriv (S.b i N) (δ:ℂ)).re := by
-  obtain ⟨_, h⟩ := hcar
+  have ⟨_, h⟩ := hcar
   have hb := (((h i N).1.differentiableAt
     (Metric.isOpen_ball.mem_nhds (on_disk S (Ioo_subset_Icc_self hδ)))).hasDerivAt.real_of_complex)
-  have hsame : (fun t => (fam.tr t).β i N) =ᶠ [𝓝 δ]
+  have hsame : (fun t => (fam.tr t).β i N) =ᶠ[𝓝 δ]
       (fun t:ℝ => (S.b i N t).re) := by
     filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
@@ -216,6 +213,5 @@
       apply (hs.vacuum.comp hj.tendsto_atTop).congr
       intro N
-      simpa [k,Function.comp_apply] using
-        (congrArg Complex.re (S.F_eq i (c (j N)) δ (Ioo_subset_Icc_self hδ))).symm
+      simp only [k,Function.comp_apply,S.F_eq i (c (j N)) δ (Ioo_subset_Icc_self hδ),Complex.ofReal_re]
     have Aeq : L 0 δ = Real.exp (-((S.L i)^4*H)) := tendsto_nhds_unique (f0 δ hδ) fv
     have Apos : 0 < L 0 δ := by rw [Aeq]; positivity
@@ -233,5 +229,5 @@
     have Vpos (x:ℝ) (hx:x∈Ioo fam.lo fam.hi) : 0 < L 4 x := by
       apply hv.trans_le
-      apply le_of_tendsto (f4 x hx)
+      apply ge_of_tendsto (f4 x hx)
       exact Eventually.of_forall fun N => by
         rw [← actual_speed_re hcar hx i (k N)]
@@ -244,5 +240,5 @@
           unfold H'
           rw [show -((S.L i)^4 * (-Real.log (L 0 x)/(S.L i)^4)) =
-            Real.log (L 0 x) by field_simp [hV.ne'] <;> ring,Real.exp_log hA]
+            Real.log (L 0 x) by field_simp [(side_pos fam.lo i).ne'],Real.exp_log hA]
         rw [hnorm]
         exact (f0 x hx).congr fun N => by
@@ -262,5 +258,5 @@
       unfold H'
       rw [Aeq,Real.log_exp]
-      field_simp [hV.ne'] <;> ring
+      field_simp [(side_pos fam.lo i).ne']
     have RE : r' δ = r := by unfold r'; rw [Peq,mul_div_cancel_right₀ _ Apos.ne']
     have EE : e' δ = e := tendsto_nhds_unique hδBranch.energy (hs.energy.comp hj.tendsto_atTop)
@@ -278,6 +274,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.actual_speed_re
-#print axioms ChargeCalibration.actual_local_limit_continuation
 
 namespace ChargeCalibration
@@ -296,3 +290,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.energyGrowth_from_actual_good_cells
```

### `TargetWardCalibration/ActualExperiment432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualExperiment432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualExperiment432.lean
+++ b/src179/TargetWardCalibration/ActualExperiment432.lean
@@ -1,3 +1,3 @@
-import ActualCurrentWardRead432
+import TargetWardCalibration.ActualCurrentWardRead432
 import ChargeCalibration.Cell
 
@@ -48,5 +48,5 @@
     atTop (𝓝 (readSum (T.coeff u) M.observed)) := by
     unfold readSum
-    exact tendsto_finset_sum _ (fun k _ => tendsto_const_nhds.mul (M.limits k))
+    exact tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul (M.limits k))
   exact ⟨T.n,T.coeff u,M.observed,T.price,tendsto_nhds_unique M.contact hlim,M.cost,T.total u⟩
 
@@ -93,6 +93,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.mass_of_actual_read
-#print axioms ChargeCalibration.experiment_of_actual_read
 
 namespace ChargeCalibration
@@ -159,6 +157,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.massCoeff_norm_le_one
-#print axioms ChargeCalibration.fixedMassTemplate
 
 namespace ChargeCalibration
@@ -181,3 +177,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.massContactZ_ne
```

### `TargetWardCalibration/ActualFixedHistorySelection432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFixedHistorySelection432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualFixedHistorySelection432.lean
+++ b/src179/TargetWardCalibration/ActualFixedHistorySelection432.lean
@@ -1,4 +1,4 @@
-import ActualAnalyticCoefficientLite
-import ActualRestrictedCurrent432
+import TargetWardCalibration.ActualAnalyticCoefficientLite
+import TargetWardCalibration.ActualRestrictedCurrent432
 import Mathlib.LinearAlgebra.Matrix.ToLin
 import Mathlib.Tactic
@@ -47,5 +47,5 @@
     Tendsto (fun j => (A j * B j) r s) atTop (𝓝 ((A₀ * B₀) r s)) := by
   simp only [Matrix.mul_apply]
-  exact tendsto_finset_sum _ fun k _ => (hA r k).mul (hB k s)
+  exact tendsto_finsetSum _ fun k _ => (hA r k).mul (hB k s)
 
 /-- Preserve the literal two-sided inverse along the actual fixed
@@ -65,5 +65,5 @@
     have hc : Tendsto (fun j => (C j*D j) r s) atTop
         (𝓝 ((1:Matrix n n ℂ) r s)) :=
-      tendsto_const_nhds.congr' (h.mono fun j hj => by rw [hj])
+      tendsto_const_nhds.congr' (h.mono fun j hj => by dsimp only; rw [hj])
     exact tendsto_nhds_unique hlim hc
   exact ⟨hprod A B A₀ B₀ hA hB (H.mono fun _ h => h.1),
@@ -96,16 +96,12 @@
     b.im=0 ∧ 0 < b.re := by
   have hre : Tendsto a atTop (𝓝 b.re) := by
-    simpa only [Function.comp_apply,Complex.ofReal_re] using
+    simpa only [Function.comp_def,Complex.ofReal_re] using
       ((Complex.continuous_re.continuousAt.tendsto).comp hlim)
   have him : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 b.im) := by
-    simpa only [Function.comp_apply,Complex.ofReal_im] using
+    simpa only [Function.comp_def,Complex.ofReal_im] using
       ((Complex.continuous_im.continuousAt.tendsto).comp hlim)
-  exact ⟨tendsto_nhds_unique him tendsto_const_nhds,hd.trans_le (le_of_tendsto hre h)⟩
+  exact ⟨tendsto_nhds_unique him tendsto_const_nhds,hd.trans_le (ge_of_tendsto hre h)⟩
 
 end
 end ChargeCalibration
 
-#print axioms ChargeCalibration.common_actual_coordinates
-#print axioms ChargeCalibration.inverse_pair_limit
-#print axioms ChargeCalibration.selected_pair_equiv
-#print axioms ChargeCalibration.real_limits_pos
```

### `TargetWardCalibration/ActualFreeSmear432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeSmear432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeSmear432.lean
+++ b/src179/TargetWardCalibration/ActualFreeSmear432.lean
@@ -1,3 +1,3 @@
-import ActualExperiment432
+import TargetWardCalibration.ActualExperiment432
 import ChargeCalibration.FreeInput
 import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@@ -17,5 +17,6 @@
 actual finite word template. -/
 structure ActualFreePair where
-  g gp : Test
+  g : Test
+  gp : Test
   compact : HasCompactSupport g ∧ HasCompactSupport gp
   real_g : ∀ x, (g x).im = 0
@@ -25,5 +26,6 @@
   mass_g : (∫ x, (g x).re) = 1
   mass_gp : (∫ x, (gp x).re) = 1
-  gap radius : ℝ
+  gap : ℝ
+  radius : ℝ
   gap_pos : 0 < gap
   radius_pos : 0 < radius
@@ -36,9 +38,10 @@
 theorem bumpLaw_univ (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
     (hm : (∫ x, (g x).re) = 1) : bumpLaw g univ = 1 := by
+  have hre : Integrable (fun x => (g x).re) volume := Complex.reCLM.integrable_comp g.integrable
   rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
-    ← ofReal_integral_eq_lintegral_ofReal g.integrable.re (Eventually.of_forall hg),hm,
+    ← ofReal_integral_eq_lintegral_ofReal hre (Eventually.of_forall hg),hm,
     ENNReal.ofReal_one]
 
-def bumpLawFinite (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
+theorem bumpLawFinite (g : Test) (hg : ∀ x, 0 ≤ (g x).re)
     (hm : (∫ x, (g x).re) = 1) : IsFiniteMeasure (bumpLaw g) :=
   ⟨by rw [bumpLaw_univ g hg hm]; exact ENNReal.one_lt_top⟩
@@ -73,13 +76,12 @@
   letI := bumpLawFinite p.g p.nonneg_g p.mass_g
   letI := bumpLawFinite p.gp p.nonneg_gp p.mass_gp
-  rw [differenceLaw,ae_map_iff diffMap_measurable.aemeasurable]
-  · rw [ae_prod_iff_ae_ae]
-    · filter_upwards [bumpLaw_support p.g] with x hx
-      filter_upwards [bumpLaw_support p.gp] with y hy
-      exact p.bounds x hx y hy
-    · exact (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
-        |>.inter (isClosed_le continuous_norm continuous_const)).measurableSet.preimage diffMap_measurable
-  · exact (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
-      |>.inter (isClosed_le continuous_norm continuous_const)).measurableSet
+  have hS : MeasurableSet {x : E4 | p.gap ≤ x 0 ∧ ‖x‖ ≤ p.radius} :=
+    ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 4)).continuous).inter
+      (isClosed_le (continuous_norm (E:=E4)) continuous_const)).measurableSet
+  rw [differenceLaw,ae_map_iff diffMap_measurable.aemeasurable hS]
+  refine (Measure.ae_prod_iff_ae_ae (hS.preimage diffMap_measurable)).mpr ?_
+  filter_upwards [bumpLaw_support p.g] with x hx
+  filter_upwards [bumpLaw_support p.gp] with y hy
+  exact p.bounds x hx y hy
 
 /-- The collaborator's abstract Separation is now the actual
@@ -92,6 +94,5 @@
     have h := differenceLaw_univ p
     rw [hz] at h
-    simp only [Measure.zero_apply] at h
-    exact zero_ne_one h
+    simp at h
   gap := p.gap
   radius := p.radius
@@ -130,5 +131,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.bumpLaw_univ
-#print axioms ChargeCalibration.differenceLaw_bounds
-#print axioms ChargeCalibration.differenceLaw_integral
```

### `TargetWardCalibration/ActualFreeWords432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeWords432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualFreeWords432.lean
+++ b/src179/TargetWardCalibration/ActualFreeWords432.lean
@@ -1,4 +1,4 @@
-import ActualFreeSmear432
-import FreeGaussianSmooth
+import TargetWardCalibration.ActualFreeSmear432
+import TargetFreeFlux.FreeGaussianSmooth
 import Mathlib.MeasureTheory.Function.LocallyIntegrable
 
@@ -32,5 +32,5 @@
     (hc : ∀ p, HasCompactSupport (profiles p)) (w : CalibrationWord) :
     IsCompact (wordCompact profiles w) :=
-  isCompact_pi_infinite fun i => hc _
+  isCompact_univ_pi fun i => hc (w.get i).profile
 
 theorem wordCompact_disjoined (profiles : CalibrationProfile → Test) (w : CalibrationWord)
@@ -38,6 +38,5 @@
       (tsupport (profiles s.profile)))) :
     wordCompact profiles w ⊆ {x | Function.Injective x} := by
-  intro x hx
-  intro i j he
+  intro x hx i j he
   rcases lt_trichotomy i j with hij|rfl|hji
   · have hz := Set.disjoint_left.mp (h.rel_get_of_lt hij)
@@ -62,5 +61,5 @@
     Finset.prod_eq_zero (Finset.mem_univ i) hzero
   apply hx
-  simp [freeWordIntegrand,hp]
+  simp only [freeWordIntegrand,hp,zero_mul]
 
 theorem freeWord_integrable (profiles : CalibrationProfile → Test) (w : CalibrationWord)
@@ -71,5 +70,5 @@
   have hp : Continuous (fun x : Fin w.length → E4 =>
       ∏ i, profiles (w.get i).profile (x i)) :=
-    continuous_finset_prod _ fun i _ => (profiles (w.get i).profile).continuous.comp (continuous_apply i)
+    continuous_finsetProd _ fun i _ => (profiles (w.get i).profile).continuous.comp (continuous_apply i)
   have hf : ContinuousOn (freeWordIntegrand profiles w) (wordCompact profiles w) :=
     hp.continuousOn.mul ((freeWordPoint_smooth w).continuousOn.mono (wordCompact_disjoined profiles w hs))
@@ -116,4 +115,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.freeWord_integrable
-#print axioms ChargeCalibration.freeValues_of_literal_rows
```

### `TargetWardCalibration/ActualGrowthDenseExtension432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualGrowthDenseExtension432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualGrowthDenseExtension432.lean
+++ b/src179/TargetWardCalibration/ActualGrowthDenseExtension432.lean
@@ -58,5 +58,7 @@
       (𝓝 (C * Real.exp (η * H))) := by
     have h0 : Tendsto (fun n => H' (x n)) atTop (𝓝 H) := by
-      simpa only [Function.comp_apply, hH] using hHC.tendsto.comp hx
+      have ht := hHC.tendsto.comp hx
+      rw [hH] at ht
+      exact ht
     exact ((Real.continuous_exp.continuousAt.tendsto.comp (h0.const_mul η)).const_mul C)
   exact le_of_tendsto_of_tendsto heL hHL hineq
@@ -64,5 +66,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.growth_of_dense_good
 
 namespace ChargeCalibration
@@ -94,5 +95,5 @@
   obtain ⟨q₀, hq₀⟩ := cutoff_exists d
   have hcell : (d.k.ν+1)*volume n₀ k ≤ η*n₀^4 :=
-    (mul_le_mul_of_nonneg_right (add_le_add_right hν 1) (volume_nonneg _ _)).trans hk
+    (mul_le_mul_of_nonneg_right (add_le_add_left hν 1) (volume_nonneg n₀ k)).trans hk
   let M' := max 0 (max M (B / n₀^4))
   have hm : M ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
@@ -121,6 +122,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.growthOn_of_upper
-#print axioms ChargeCalibration.energyGrowth_from_good_couplings
 
 namespace ChargeCalibration
@@ -140,3 +139,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.goodApproaches_countable_exception
```

### `TargetWardCalibration/ActualMassContact432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualMassContact432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualMassContact432.lean
+++ b/src179/TargetWardCalibration/ActualMassContact432.lean
@@ -1,4 +1,4 @@
-import ActualPhysicalWardResidual432
-import ActualSelectedExperiment432
+import TargetWardCalibration.ActualPhysicalWardResidual432
+import TargetWardCalibration.ActualSelectedExperiment432
 
 /-! Original Vacuum(19) on the exact physical current, with the
@@ -40,9 +40,10 @@
                   A.coeff j 0 1 • qRefSlotField tr i N 0 (A.full j) t h profiles ⟨.current .T 3 0,.g⟩)),
     expect_two_current_expand _ _ _ _ _ _ _ _ _ _ _
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _) h1]
-  simp [Fin.sum_univ_two,ActualRestrictedCurrent.coeff,qRefWordRead,massWord,kindIndex]
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _) h1]
+  simp [Fin.sum_univ_two,ActualRestrictedCurrent.coeff,qRefWordRead,massWord,kindIndex,Pi.mul_def]
+  ring
 
 theorem physicalMassRead_eq {tr : Trajectory} {i N : ℕ}
@@ -72,5 +73,5 @@
   have hmove : Tendsto (fun j => ∑ k, massPlaneCoeff (u j) k * f j k)
       atTop (𝓝 (∑ k, massPlaneCoeff u₀ k * v k)) := by
-    apply tendsto_finset_sum
+    apply tendsto_finsetSum
     intro k _
     exact (((Complex.continuous_conj.tendsto _).comp (hu k.2.1)).mul
@@ -78,10 +79,7 @@
   have he := tendsto_nhds_unique hmove h
   rw [← he]
-  exact tendsto_finset_sum _ fun k _ => tendsto_const_nhds.mul (hv k)
+  exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hv k)
 
 end
 end ChargeCalibration
 
-#print axioms ChargeCalibration.physicalMassWord_eq
-#print axioms ChargeCalibration.physicalMassRead_eq
-#print axioms ChargeCalibration.mass_contact_freeze
```

### `TargetWardCalibration/ActualPhysicalWardColumns432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardColumns432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardColumns432.lean
+++ b/src179/TargetWardCalibration/ActualPhysicalWardColumns432.lean
@@ -1,3 +1,3 @@
-import ActualSelectedCurrent432
+import TargetWardCalibration.ActualSelectedCurrent432
 import Mathlib.Tactic
 
@@ -7,5 +7,5 @@
 current words at q are exactly their level-zero bare rows. -/
 namespace ChargeCalibration
-open LatticeGap GoT Filter Topology
+open LatticeGap GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
 open scoped BigOperators ComplexConjugate
 noncomputable section
@@ -24,5 +24,5 @@
     conjugatePlane ((u:ℂ) • z) = (u:ℂ) • conjugatePlane z := by
   ext r
-  simp [conjugatePlane_apply,PiLp.smul_apply,smul_eq_mul]
+  simp [conjugatePlane_apply,PiLp.smul_apply]
 
 /-- Actual fitted inverse matrix commutes with conjugation on the
@@ -60,6 +60,9 @@
   | zero => rfl
   | succ q ih =>
-    simp only [ActualRestrictedCurrent.coeff,reflectedRestricted,ih,H j q]
-    rw [← Complex.ofReal_inv,conjugatePlane_real_smul]
+    rw [ActualRestrictedCurrent.coeff,ih]
+    change (((Real.sqrt L:ℝ):ℂ)⁻¹) • (A.B j q).symm (conjugatePlane (A.coeff j q)) = _
+    rw [H j q,← Complex.ofReal_inv,← conjugatePlane_real_smul]
+    simp only [Complex.ofReal_inv]
+    rfl
 
 /-- Raw smears are linear both in the physical polynomial and in
@@ -83,5 +86,5 @@
     rawSmear tr i N P (z•f)=z•rawSmear tr i N P f := by
   funext U
-  simp only [rawSmear,Pi.smul_apply,SchwartzMap.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
+  simp only [rawSmear,Pi.smul_apply,smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
   apply Finset.sum_congr rfl
   intro x _
@@ -131,14 +134,12 @@
       conj (A.coeff j q 0) • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .S μ α,p⟩ +
       conj (A.coeff j q 1) • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .T μ α,p⟩ := by
-  have he := physicalCurrent_eq_qCombination (reflectedRestricted A) hL j hmesh hN
+  have he := physicalCurrent_eq_qCombination (i := i) (reflectedRestricted A) hL j hmesh hN
     t h μ α profiles p
-  simpa [reflectedRestricted_coeff A H,reflectedRestricted,conjugatePlane_apply] using he
+  rw [reflectedRestricted_coeff A H] at he
+  simpa [reflectedRestricted,conjugatePlane_apply] using he
 
 end
 end ChargeCalibration
 
-#print axioms ChargeCalibration.reflectedRestricted_coeff
-#print axioms ChargeCalibration.physicalCurrent_eq_qCombination
-#print axioms ChargeCalibration.reflectedCurrent_eq_qCombination
 
 namespace ChargeCalibration
@@ -158,8 +159,8 @@
     calc
       _ = planeMap (planeMatrix (A.B j q).toContinuousLinearMap) (conjugatePlane z) r := by
-        rw [planeMap_matrix]
+        rw [planeMap_matrix]; rfl
       _ = conj (planeMap (planeMatrix (A.B j q).toContinuousLinearMap) z r) := by
         simp only [planeMap_apply,conjugatePlane_apply,map_sum,map_mul,H]
-      _ = _ := by rw [planeMap_matrix,conjugatePlane_apply]
+      _ = _ := by rw [planeMap_matrix,conjugatePlane_apply]; rfl
   intro j q z
   apply (A.B j q).injective
@@ -169,3 +170,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.realCurrentSteps_of_real_forward
```

### `TargetWardCalibration/ActualPhysicalWardResidual432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardResidual432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualPhysicalWardResidual432.lean
+++ b/src179/TargetWardCalibration/ActualPhysicalWardResidual432.lean
@@ -1,3 +1,3 @@
-import ActualPhysicalWardColumns432
+import TargetWardCalibration.ActualPhysicalWardColumns432
 
 /-! Actual fixed-period local algebra is applied to the original
@@ -6,5 +6,5 @@
 stencil equality and expectation linearity. -/
 namespace ChargeCalibration
-open LatticeGap LatticeDag GoT Filter Topology
+open LatticeGap LatticeDag GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
 open scoped BigOperators ComplexConjugate
 noncomputable section
@@ -33,5 +33,4 @@
   rw [add_mul,smul_mul_assoc,smul_mul_assoc,Compact.expect_add β m ha hb,
     Compact.expect_smul,Compact.expect_smul]
-  rfl
 
 /-- All finite readings below use the same physical A, same
@@ -68,7 +67,8 @@
       derivativeCurrentCombination tr i N q (A.full j) t h (P.read (tr.a q))
         μ α p (conjugatePlane (A.coeff j q)) := by
-  have h := physicalDerivativeCurrent_eq (reflectedRestricted A) hL j hmesh hN
+  have h := physicalDerivativeCurrent_eq (i := i) (reflectedRestricted A) hL j hmesh hN
     t h μ α ν P p f hp
-  simpa [reflectedRestricted_coeff A H,reflectedRestricted] using h
+  rw [reflectedRestricted_coeff A H] at h
+  simpa [reflectedRestricted] using h
 
 /-- One nested ordered word has both ordinary current derivatives,
@@ -104,20 +104,19 @@
   have hp : P.read (tr.a q) p = (tr.a q:ℂ) • profile [ν] (if second then P.f2 else P.f1) := by
     cases second <;> rfl
-  have h1 := physicalReflectedDerivative_eq A hL H j hmesh hN t h ν 3 ν P p _ hp
-  have h2 := physicalDerivativeCurrent_eq A hL j hmesh hN t h μ 0 μ P (.df μ) P.f rfl
+  have h1 := physicalReflectedDerivative_eq (i := i) A hL H j hmesh hN t h ν 3 ν P p _ hp
+  have h2 := physicalDerivativeCurrent_eq (i := i) A hL j hmesh hN t h μ 0 μ P (.df μ) P.f rfl
   unfold physicalNestedWord
   rw [h1,h2]
   unfold derivativeCurrentCombination
   rw [expect_two_current_expand _ _ _ _ _ _ _ _ _ _ _
-    (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-    (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-    (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-    (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-    (Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _))]
+    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+    (Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _))]
   simp only [qRefWordRead,nestedWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
-    mul_one,Pi.mul_apply,p,conjugatePlane_apply,div_eq_mul_inv,Complex.ofReal_pow,
-    Complex.ofReal_inv]
-  simp only [mul_assoc]
+    mul_one,p,conjugatePlane_apply,div_eq_mul_inv,Complex.ofReal_pow,Complex.ofReal_inv]
+  simp only [mul_assoc,Pi.mul_def]
   ring
 
@@ -125,9 +124,7 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.physicalDerivativeCurrent_eq
-#print axioms ChargeCalibration.physicalNestedWord_eq
 
 namespace ChargeCalibration
-open LatticeGap LatticeDag GoT Filter Topology
+open LatticeGap LatticeDag GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
 open scoped BigOperators ComplexConjugate
 noncomputable section
@@ -148,12 +145,12 @@
        A.coeff j q 1 * yDivergence (qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q))) .T) := by
   unfold physicalDivergenceRead yDivergence
-  simp_rw [physicalDerivativeCurrent_eq A hL j hmesh hN t h _ 0 _ P (.dg _) P.g rfl,
+  simp_rw [physicalDerivativeCurrent_eq (i := i) A hL j hmesh hN t h _ 0 _ P (.dg _) P.g rfl,
     derivativeCurrentCombination,
     expect_one_current_expand _ _ _ _ _ _ _
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)
-      (qRefSlotField_good_actual _ _ _ _ _ _ _ _)]
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
+      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)]
   simp only [divergenceWord,qRefWordRead,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
-    div_eq_mul_inv,Complex.ofReal_inv,Finset.sum_add_distrib,← Finset.mul_sum]
+    div_eq_mul_inv,Complex.ofReal_inv,Finset.sum_add_distrib,← Finset.mul_sum,Pi.mul_def]
   ring
 
@@ -193,5 +190,13 @@
   unfold physicalNestedFlux
   simp_rw [physicalNestedWord_eq A hL H j hmesh hN t h P]
-  exact sum_nested_four_terms _ _ _ _ _ _ _ _ _
+  exact sum_nested_four_terms (↑((tr.a q)⁻¹^2):ℂ)
+    (conj (A.coeff j q 0) * A.coeff j q 0)
+    (conj (A.coeff j q 0) * A.coeff j q 1)
+    (conj (A.coeff j q 1) * A.coeff j q 0)
+    (conj (A.coeff j q 1) * A.coeff j q 1)
+    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .S ν μ b))
+    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .T ν μ b))
+    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .S ν μ b))
+    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .T ν μ b))
 
 /-- Physical bilinear derivative read: ordinary ∂ on B is
@@ -244,5 +249,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.physicalDivergence_eq
-#print axioms ChargeCalibration.physicalNestedFlux_eq
-#print axioms ChargeCalibration.actualColumnWard_from_physical
```

### `TargetWardCalibration/ActualQReferenceBounds432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceBounds432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceBounds432.lean
+++ b/src179/TargetWardCalibration/ActualQReferenceBounds432.lean
@@ -1,3 +1,3 @@
-import ActualQReferenceLift432
+import TargetWardCalibration.ActualQReferenceLift432
 import Mathlib.Tactic
 
@@ -23,6 +23,6 @@
 of an arbitrarily prescribed epsilon. -/
 theorem qref_power_bound (a aq w ε C D x y : ℝ)
-    (ha : 0<a) (hq : 0<aq) (hC : 0≤C) (hD : 0≤D)
-    (hx0 : 0≤x) (hy0 : 0≤y)
+    (ha : 0<a) (hq : 0<aq) (hC : 0≤C) (_hD : 0≤D)
+    (_hx0 : 0≤x) (hy0 : 0≤y)
     (hx : x ≤ C*(aq/a)^(w-4+ε/2))
     (hy : y ≤ D*a^(-ε/2)) :
@@ -37,6 +37,5 @@
       rw [qref_power_cancel a aq w (ε/2) ha hq]
       have he : a^(-ε/2)*a^(-ε/2) = a^(-ε) := by
-        rw [← Real.rpow_add ha]
-        congr 1 <;> ring
+        rw [← Real.rpow_add ha, show -ε/2 + -ε/2 = -ε by ring]
       calc
         _ = C*D*aq^(w-4+ε/2)*(a^(-ε/2)*a^(-ε/2)) := by ring
@@ -101,4 +100,5 @@
       unfold qRefRaw
       rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha']
+      rfl
     _ ≤ a^(w-4)*(K*(u*x)) := mul_le_mul_of_nonneg_left hc ha'
     _ = K*(a^(w-4)*x*u) := by ring
@@ -108,6 +108,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.qref_power_cancel
-#print axioms ChargeCalibration.qref_power_bound
-#print axioms ChargeCalibration.basisRaw_coeff_bound
-#print axioms ChargeCalibration.qref_raw_coefficient_bound
```

### `TargetWardCalibration/ActualQReferenceLift432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceLift432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualQReferenceLift432.lean
+++ b/src179/TargetWardCalibration/ActualQReferenceLift432.lean
@@ -1,3 +1,3 @@
-import ActualCalibrationRawRoster432
+import TargetWardCalibration.ActualCalibrationRawRoster432
 import LatticeGap.Checks.Expect
 import Mathlib.Tactic
@@ -9,5 +9,5 @@
 noncomputable section
 open scoped BigOperators Matrix
-open LatticeGap XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
+open LatticeGap XuGap.ActualFiniteSU2OverlapU01 GoT MeasureTheory
 
 namespace ChargeCalibration
@@ -21,5 +21,6 @@
 
 theorem oldPairContact_B2 : oldPairContact 2 3 = -3 := by
-  norm_num [oldPairContact,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four]
+  norm_num [oldPairContact,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,
+    Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
 
 /-- This is an equality of the actual normalized finite lattice mean.
@@ -71,5 +72,6 @@
     calc
       _ = a^(4:ℝ) * a^(w-4) * a^(-(l.weight:ℝ)/2) *
-        a^(-(r.weight:ℝ)/2) := by rw [Real.rpow_natCast]
+        a^(-(r.weight:ℝ)/2) := by
+          rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
       _ = a^(4+(w-4)+(-(l.weight:ℝ)/2)+(-(r.weight:ℝ)/2)) := by
         rw [Real.rpow_add ha,Real.rpow_add ha,Real.rpow_add ha]
@@ -90,9 +92,12 @@
     map_smul,map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm,smul_smul]
   simp_rw [← mul_assoc]
-  rw [pairWeight_cancel a ha l r w hw,one_smul]
+  rw [show (a:ℂ)^4 * ((a^(w-4):ℝ):ℂ) * ((a^(-(r.weight:ℝ)/2):ℝ):ℂ) * ((a^(-(l.weight:ℝ)/2):ℝ):ℂ) =
+      (a:ℂ)^4 * ((a^(w-4):ℝ):ℂ) * ((a^(-(l.weight:ℝ)/2):ℝ):ℂ) * ((a^(-(r.weight:ℝ)/2):ℝ):ℂ) by ring,
+    pairWeight_cancel a ha l r w hw,one_smul]
 
 /-- Actual minimal pair basis, with no constant and no profile derivative. -/
 structure MinPairBasis (ι : Type*) where
-  left right : ι → Letter
+  left : ι → Letter
+  right : ι → Letter
   halfWeight : ℕ
   sameWeight : ∀ p, (left p).weight + (right p).weight = halfWeight
@@ -182,9 +187,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.oldPairContact_B1
-#print axioms ChargeCalibration.oldPairContact_B2
-#print axioms ChargeCalibration.mean_subtract_contact
-#print axioms ChargeCalibration.qRefRaw_dim
-#print axioms ChargeCalibration.qRefRaw_at_site
 
 namespace ChargeCalibration
@@ -199,5 +199,5 @@
   | zero => simp [orderedInverse]
   | succ e ih =>
-    simp only [Nat.add_succ,orderedInverse,ih,Nat.add_assoc,LinearMap.comp_assoc]
+    rw [← Nat.add_assoc,orderedInverse,ih,orderedInverse,LinearMap.comp_assoc,Nat.add_assoc]
 
 theorem qReading_comp {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
@@ -209,5 +209,5 @@
   have h : ((aT/aq:ℝ):ℂ)^4 = ((aT/ar:ℝ):ℂ)^4 * ((ar/aq:ℝ):ℂ)^4 := by
     push_cast
-    field_simp [har.ne',haq.ne'] <;> ring
+    field_simp [har.ne',haq.ne']
   rw [h]
 
@@ -243,5 +243,5 @@
   have h : (ar:ℂ)^4 * (((aq/ar:ℝ):ℂ)^4 * ((aq:ℂ)^4)⁻¹) = 1 := by
     push_cast
-    field_simp [har.ne',haq.ne'] <;> ring
+    field_simp [har.ne',haq.ne']
   rw [h,one_smul]
 
@@ -264,11 +264,8 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.qReading_comp
-#print axioms ChargeCalibration.fixedReference_read
-#print axioms ChargeCalibration.fixedReference_terminal_read
 
 namespace ChargeCalibration
 open scoped BigOperators
-open LatticeGap XuGap.ActualFiniteSU2OverlapU01
+open LatticeGap XuGap.ActualFiniteSU2OverlapU01 GoT
 
 /-- Bare row conversion is one linear map, shared by every normalized
@@ -286,5 +283,5 @@
     intro c x
     unfold basisRaw
-    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
+    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]
     apply Finset.sum_congr rfl
     intro p _
@@ -314,5 +311,5 @@
 def rawSmear (tr : Trajectory) (i N : ℕ) (Q : Raw) (f : Test)
     (U : Config (tr.size i N)) : Obs (tr.size i N) :=
-  ∑ x, (tr.a N ^ 4 : ℂ) • (f (tr.pos i N x) • polyAt (tr.a N) U x Q)
+  ∑ x, (tr.a N ^ 4 : ℂ) • ((f : E4 → ℂ) (tr.pos i N x) • polyAt (tr.a N) U x Q)
 
 theorem rawSmear_of_ren_single {tr : Trajectory} (R : Renormalization tr)
@@ -331,9 +328,7 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.fixedReference_raw
-#print axioms ChargeCalibration.rawSmear_of_ren_single
 
 namespace ChargeCalibration
-open LatticeGap XuGap.ActualFiniteSU2OverlapU01 Filter Topology GoT Set
+open LatticeGap XuGap.ActualFiniteSU2OverlapU01 GoT Filter Topology GoT Set
 open scoped BigOperators
 
@@ -392,5 +387,8 @@
     qRefTag C q d aT aq t h tag ∈ polyDim
       (match tag with | .B1 | .B2 => 6 | .current _ _ _ => 7) := by
-  cases tag <;> exact qRefRaw_dim _ _ _ _ _ _ _ _ _ _ _ _
+  cases tag with
+  | B1 => exact qRefRaw_dim oldEvenBasis _ _ _ _ _ _ _ _ _ _ _
+  | B2 => exact qRefRaw_dim oldEvenBasis _ _ _ _ _ _ _ _ _ _ _
+  | current _ _ _ => exact qRefRaw_dim oldOddBasis _ _ _ _ _ _ _ _ _ _ _
 
 /-- Actual physical q-reference field on the same terminal lattice,
@@ -420,5 +418,9 @@
 Native profile [μ] performs the exact old-axis μ→time-first μ+1. -/
 structure ActualCalibrationProfiles where
-  g gp f f1 f2 : Test
+  g : Test
+  gp : Test
+  f : Test
+  f1 : Test
+  f2 : Test
   compact : HasCompactSupport g ∧ HasCompactSupport gp ∧
     HasCompactSupport f ∧ HasCompactSupport f1 ∧ HasCompactSupport f2
@@ -459,8 +461,8 @@
     rw [hf]
     exact (base.differentiableAt.hasFDerivAt.comp x A.hasFDerivAt).fderiv
-  simp only [profile,List.foldr_cons,List.foldr_nil,SchwartzMap.smul_apply,
-    SchwartzMap.pderivCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
+  simp only [profile,List.foldr_cons,List.foldr_nil,smul_apply,
+    LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
   rw [hd]
-  simp only [ContinuousLinearMap.comp_apply,A,ContinuousLinearMap.smul_apply,
+  simp only [ContinuousLinearMap.comp_apply,A,smul_apply,
     ContinuousLinearMap.id_apply,map_smul,Complex.real_smul,smul_eq_mul]
   rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ haq.ne',Complex.ofReal_one,one_mul]
@@ -502,6 +504,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.evenCoord_read
-#print axioms ChargeCalibration.oddCoord_read
-#print axioms ChargeCalibration.qRefTag_dim
-#print axioms ChargeCalibration.actual_q_panel_read
```

### `TargetWardCalibration/ActualRestrictedCurrent432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualRestrictedCurrent432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualRestrictedCurrent432.lean
+++ b/src179/TargetWardCalibration/ActualRestrictedCurrent432.lean
@@ -1,4 +1,4 @@
-import ActualQReferenceLift432
-import ActualUniformColumnChain432
+import TargetWardCalibration.ActualQReferenceLift432
+import TargetWardCalibration.ActualUniformColumnChain432
 
 /-! Actual two-current plane as restriction of the minimal odd
@@ -43,18 +43,20 @@
   u : History → Plane
   unit : ∀ H, ‖u H‖=1
-  mesh spin curvature : History → ℕ → ℝ
+  mesh : History → ℕ → ℝ
+  spin : History → ℕ → ℝ
+  curvature : History → ℕ → ℝ
   mesh_zero : ∀ H, mesh H 0=a0
-  mesh_pos : ∀ H q, 0<mesh H q
-  spin_pos : ∀ H q, 0<spin H q
-  curvature_pos : ∀ H q, 0<curvature H q
-  spacing : ∀ H q, mesh H q=L*mesh H (q+1)
+  mesh_pos : ∀ H q, 0 < mesh H q
+  spin_pos : ∀ H q, 0 < spin H q
+  curvature_pos : ∀ H q, 0 < curvature H q
+  spacing : ∀ H q, mesh H q = L * mesh H (q+1)
   intertwine : ∀ H q μ α (z : Plane),
     (full H).inverse7 q (currentEmbed (full H).E7 μ α z) =
       ((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed (full H).E7 μ α ((B H q).symm z)
   fixed_step_bound : ∀ q, ∃ C ≥ 1, ∀ H,
-    ‖(B H q).toContinuousLinearMap‖^2≤C
-  late_uniform : ∀ ε>0, ∃ J, ∀ H q, J≤q →
-    ‖(B H q).toContinuousLinearMap-ContinuousLinearMap.id ℂ Plane‖≤ε
-  spin_uniform : ∀ ν>0, ∃ C>0, ∀ H q,
+    ‖(B H q).toContinuousLinearMap‖^2 ≤ C
+  late_uniform : ∀ ε > 0, ∃ J, ∀ H q, J ≤ q →
+    ‖(B H q).toContinuousLinearMap - ContinuousLinearMap.id ℂ Plane‖ ≤ ε
+  spin_uniform : ∀ (ν : ℝ), 0 < ν → ∃ C > 0, ∀ H q,
     (curvature H q)^2*(spin H q)^2 ≤ C*(L^ν)^q
 
@@ -87,6 +89,7 @@
     A.coeff H q = Real.sqrt L • (A.B H q) (A.coeff H (q+1)) := by
   rw [ActualRestrictedCurrent.coeff,map_smul,ContinuousLinearEquiv.apply_symm_apply,
-    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,
-    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hL).ne'),one_smul]
+    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
+  have hs : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hL).ne'
+  simp [hs]
 
 /-- Thus the actual source produces the uniform chain data; the
@@ -117,8 +120,8 @@
   have hr : (1/L)^4 * L^(7/2:ℝ) = (Real.sqrt L)⁻¹ := by
     calc
-      _ = L^(7/2:ℝ)/L^4 := by field_simp [hL.ne'] <;> ring
-      _ = L^(7/2:ℝ)/L^(4:ℝ) := by rw [Real.rpow_natCast]
+      _ = L^(7/2:ℝ)/L^4 := by field_simp [hL.ne']
+      _ = L^(7/2:ℝ)/L^(4:ℝ) := by rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
       _ = L^((7/2:ℝ)-4) := by rw [Real.rpow_sub hL]
-      _ = L^(-(1/2:ℝ)) := by congr 1 <;> norm_num
+      _ = L^(-(1/2:ℝ)) := by norm_num
       _ = _ := by rw [Real.rpow_neg hL.le,Real.sqrt_eq_rpow]
   exact_mod_cast hr
@@ -139,9 +142,10 @@
       div_self (A.mesh_pos H 0).ne']
   | succ q ih =>
-    change qReading _ 0 (q+1) (A.mesh H (q+1)) (A.mesh H 0) _ = _
     rw [qReading_comp _ 0 q 1 _ (A.mesh H q) _ (A.mesh_pos H q) (A.mesh_pos H 0),ih]
     simp only [zero_add,qReading,orderedInverse,LinearMap.comp_apply,LinearMap.id_apply]
     rw [show A.mesh H (q+1)/A.mesh H q = 1/L by
-      rw [A.spacing H q]; field_simp [(A.mesh_pos H (q+1)).ne',hL.ne'] <;> ring]
+      rw [A.spacing H q]; field_simp [(A.mesh_pos H (q+1)).ne',hL.ne']]
+    simp only [Nat.add_zero]
+    change (((1/L:ℝ):ℂ)^4) • ((A.full H).inverse7 q) ((currentEmbed (A.full H).E7 μ α) (A.coeff H q)) = _
     rw [A.intertwine H q μ α,smul_smul,current_step_scale hL]
     rw [ActualRestrictedCurrent.coeff,map_smul]
@@ -149,5 +153,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.ActualRestrictedCurrent.coeff_nonzero
-#print axioms ChargeCalibration.ActualRestrictedCurrent.coeff_transport
-#print axioms ChargeCalibration.ActualRestrictedCurrent.qReading_current
```

### `TargetWardCalibration/ActualRootedScalarExtraction432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualRootedScalarExtraction432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualRootedScalarExtraction432.lean
+++ b/src179/TargetWardCalibration/ActualRootedScalarExtraction432.lean
@@ -1,3 +1,3 @@
-import ActualScalarPanel432
+import TargetWardCalibration.ActualScalarPanel432
 import Mathlib.Tactic
 
@@ -8,5 +8,5 @@
 No independent numerical scalar table is fitted. -/
 namespace ChargeCalibration
-open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
+open XuGap.ActualFiniteSU2OverlapU01 LatticeGap GoT
 open scoped BigOperators
 noncomputable section
@@ -159,5 +159,5 @@
     (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
     (profiles : CalibrationProfile → Test) where
-  outputs : ∀ N s : ℕ, List (Raw × Test) → List (RootedOutputRecord (tr.size i s))
+  outputs : ℕ → ∀ s : ℕ, List (Raw × Test) → List (RootedOutputRecord (tr.size i s))
   odd_payload_parity : ∀ N s w (R : RootedOutputRecord (tr.size i s)),
     R ∈ outputs N s (actualScalarInput tr N q (columns N) (t N) (h N) profiles w) →
@@ -178,6 +178,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.RootedOutputRecord.exact_split
-#print axioms ChargeCalibration.RootedOutputRecord.extracted_flat_zero
-#print axioms ChargeCalibration.RootedOutputRecord.scalar_split_bound
-#print axioms ChargeCalibration.rootedScalar_odd_zero
```

### `TargetWardCalibration/ActualScalarPanel432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualScalarPanel432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualScalarPanel432.lean
+++ b/src179/TargetWardCalibration/ActualScalarPanel432.lean
@@ -1,3 +1,3 @@
-import ActualFreeWords432
+import TargetWardCalibration.ActualFreeWords432
 
 /-! Exact partition reduction for the literal calibration roster.
@@ -57,5 +57,5 @@
 
 theorem nested_in_roster (k l : CurrentKind) (ν μ : Fin 4) (second : Bool) :
-    ∃ r (j : Fin (readTemplate r).n), (readTemplate r).word j = nestedWord k l ν μ second := by
+    ∃ (r : ReadKind) (j : Fin (readTemplate r).n), (readTemplate r).word j = nestedWord k l ν μ second := by
   refine ⟨nestedReadKind k l,?_⟩
   rw [nestedReadKind_template]
@@ -80,5 +80,5 @@
     (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
     (profiles : CalibrationProfile → Test) where
-  scalarAtRoot : ∀ N s : ℕ, List (Raw × Test) → Finset ℕ →
+  scalarAtRoot : ℕ → ∀ s : ℕ, List (Raw × Test) → Finset ℕ →
     Site (tr.size i s) → ℂ
   odd_root : ∀ N s w B root, oddSubset w B →
@@ -127,6 +127,6 @@
     rw [hw] at hl
     have hz : Tendsto (fun n => A.terminal (c n) w B) atTop (𝓝 0) := by
-      simpa only [A.terminal_odd_zero _ _ _ ho] using
-        (tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ)))
+      simp_rw [A.terminal_odd_zero _ w B ho]
+      exact tendsto_const_nhds
     exact tendsto_nhds_unique hl hz
 
@@ -146,5 +146,6 @@
     oddSubset (nestedWord k l ν μ second) {0,2} ∧
     oddSubset (nestedWord k l ν μ second) {0,3} := by
-  simp [oddSubset,nestedWord,CalibrationTag.odd] <;> decide
+  cases second <;> constructor <;>
+    simp [oddSubset,nestedWord,CalibrationTag.odd,Finset.filter_insert,Finset.filter_singleton]
 
 theorem nestedPartition_literal {c : ℕ → ℕ} (P : ActualScalarLimits c)
@@ -171,5 +172,6 @@
     (F : ActualFreeCalibration) (p : Frame) (L : ℝ) (q : ℕ) (W C₀ ε : ℝ)
     (observed : CalibrationWord → ℂ) where
-  price remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
+  price : (r : ReadKind) → Fin (readTemplate r).n → ℝ
+  remainder : (r : ReadKind) → Fin (readTemplate r).n → ℝ
   bounds : ∀ r, Estimates (templateExpansion r observed (actualPartitionWord P.scalar)
       (freeWordRead (F.base.read 1)) (price r) (remainder r)) (rowScale r p) L q W C₀ ε
@@ -193,5 +195,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.partitionFour_parity
-#print axioms ChargeCalibration.terminal_partition_tendsto
-#print axioms ChargeCalibration.rawPanel_of_actual_scalars
```

### `TargetWardCalibration/ActualSelectedCalibration432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCalibration432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCalibration432.lean
+++ b/src179/TargetWardCalibration/ActualSelectedCalibration432.lean
@@ -1,5 +1,5 @@
-import ActualFixedHistorySelection432
-import ActualCalibrationBumps432
-import ActualScalarPanel432
+import TargetWardCalibration.ActualFixedHistorySelection432
+import TargetWardCalibration.ActualCalibrationBumps432
+import TargetWardCalibration.ActualScalarPanel432
 
 /-! Explicit countable roster of the actual fixed-level selection.
@@ -24,5 +24,5 @@
     first | contradiction | rfl | omega
 
-instance : Countable CalibrationProfile := Countable.of_injective profileCode profileCode_injective
+instance : Countable CalibrationProfile := profileCode_injective.countable
 
 abbrev TagCode := Unit ⊕ (Unit ⊕ (Fin 2 × Fin 4 × Fin 4))
@@ -39,5 +39,5 @@
   cases k <;> cases l <;> simp_all
 
-instance : Countable CalibrationTag := Countable.of_injective tagCode tagCode_injective
+instance : Countable CalibrationTag := tagCode_injective.countable
 
 def slotCode (s : CalibrationSlot) : TagCode × ℕ := (tagCode s.tag,profileCode s.profile)
@@ -52,8 +52,8 @@
   · exact profileCode_injective h.2
 
-instance : Countable CalibrationSlot := Countable.of_injective slotCode slotCode_injective
+instance : Countable CalibrationSlot := slotCode_injective.countable
 
 def admittedWord (w : CalibrationWord) : Prop :=
-  ∃ r (j : Fin (readTemplate r).n), w.Sublist ((readTemplate r).word j)
+  ∃ (r : ReadKind) (j : Fin (readTemplate r).n), w.Sublist ((readTemplate r).word j)
 
 local instance : DecidablePred admittedWord := Classical.decPred _
@@ -80,5 +80,6 @@
     (mass : ActualMassTemplate C) where
   columns : ℕ → ActualMinColumns
-  t h : ℕ → ℝ
+  t : ℕ → ℝ
+  h : ℕ → ℝ
   E6 : (LowEvenIndex → ℂ) ≃ₗ[ℂ] (LowEvenIndex → ℂ)
   E7 : (LowOddIndex → ℂ) ≃ₗ[ℂ] (LowOddIndex → ℂ)
@@ -122,5 +123,5 @@
   | .inr (.inr (.inr (.inr (.inr (.inr (.inl (q,which))))))) =>
       if which=0 then (A.physical.spin j q : ℂ) else (A.physical.curvature j q : ℂ)
-  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =>
+  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
       qRefWordRead tr i (c j) 0 (A.columns (c j)) (A.t (c j)) (A.h (c j))
         mass.profiles (mass.word k)
@@ -193,5 +194,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.select_calibration_coordinates
-#print axioms ChargeCalibration.selectedQRead
-#print axioms ChargeCalibration.selectedScalarRead
```

### `TargetWardCalibration/ActualSelectedColumns432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedColumns432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedColumns432.lean
+++ b/src179/TargetWardCalibration/ActualSelectedColumns432.lean
@@ -1,3 +1,3 @@
-import ActualSelectedCurrent432
+import TargetWardCalibration.ActualSelectedCurrent432
 
 /-! The same countable selection carries forward+inverse entries.
@@ -13,11 +13,10 @@
     LinearMap.toMatrix' E.toLinearMap * LinearMap.toMatrix' E.symm.toLinearMap = 1 ∧
     LinearMap.toMatrix' E.symm.toLinearMap * LinearMap.toMatrix' E.toLinearMap = 1 := by
-  have h1 : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by
-    ext x
-    exact E.apply_symm_apply x
-  have h2 : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by
-    ext x
-    exact E.symm_apply_apply x
+  have h1 : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
+    LinearMap.ext fun x => E.apply_symm_apply x
+  have h2 : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id :=
+    LinearMap.ext fun x => E.symm_apply_apply x
   rw [← LinearMap.toMatrix'_comp,h1,← LinearMap.toMatrix'_comp,h2,LinearMap.toMatrix'_id]
+  exact ⟨rfl,rfl⟩
 
 def evenColumnKey {m : ℕ} (q : ℕ) (which : Fin 2) (r t : LowEvenIndex) :
@@ -115,10 +114,14 @@
     (fun n => LinearMap.toMatrix' (planeEquivMatrix (A.physical.B (j n) q)).symm.toLinearMap)
   · intro r t
-    simpa [planeEquivMatrix_apply,planeMatrix,selectedTransportMatrix,transportKey,
-      ActualSelectionInput.coordinate] using B (transportKey q r t)
+    have h0 := B (transportKey q r t)
+    simp only [ActualSelectionInput.coordinate,transportKey,if_true] at h0
+    refine h0.congr fun n => ?_
+    exact (planeEquivMatrix_apply (A.physical.B (j n) q) r t).symm
   · intro r t
-    simpa [← planeEquivMatrix_symm,planeEquivMatrix_apply,planeMatrix,
-      selectedTransportInverse,invTransportKey,ActualSelectionInput.coordinate] using
-      B (invTransportKey q r t)
+    have h1 := B (invTransportKey q r t)
+    simp only [ActualSelectionInput.coordinate,invTransportKey,show (1:Fin 2) ≠ 0 by decide,if_false] at h1
+    refine h1.congr fun n => ?_
+    rw [← planeEquivMatrix_symm]
+    exact (planeEquivMatrix_apply (A.physical.B (j n) q).symm r t).symm
   · exact Eventually.of_forall fun n => matrixEquiv_inverse (planeEquivMatrix (A.physical.B (j n) q))
 
@@ -126,7 +129,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.selectedEven_inverse
-#print axioms ChargeCalibration.selectedOdd_inverse
-#print axioms ChargeCalibration.selectedTransport_inverse
 
 namespace ChargeCalibration
@@ -140,5 +140,5 @@
     Tendsto (fun j => (A j *ᵥ x) r) atTop (𝓝 ((A₀ *ᵥ x) r)) := by
   simp only [Matrix.mulVec, dotProduct]
-  exact tendsto_finset_sum _ fun t _ => (hA r t).mul tendsto_const_nhds
+  exact tendsto_finsetSum _ fun t _ => (hA r t).mul tendsto_const_nhds
 
 /-- The selected full minimal odd inverse columns restrict to the
@@ -169,5 +169,5 @@
   have hz : Tendsto (fun n => (A.physical.B (j n) q).symm z) atTop
       (𝓝 (planeMap (selectedTransportInverse b q) z)) := by
-    exact (ContinuousLinearMap.apply ℂ z).continuous.tendsto _ |>.comp hB
+    exact (ContinuousLinearMap.apply ℂ Plane z).continuous.tendsto _ |>.comp hB
   have he : Tendsto (fun n => ((L^(7/2:ℝ):ℝ):ℂ) •
       currentEmbed A.E7 μ α ((A.physical.B (j n) q).symm z)) atTop
@@ -188,5 +188,5 @@
       (𝓝 ((((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed A.E7 μ α
         (planeMap (selectedTransportInverse b q) z)) r)) := by
-    simpa only [Function.comp_apply,hsame] using h₂
+    simpa only [Function.comp_def,hsame] using h₂
   exact tendsto_nhds_unique h₁ h₂'
 
@@ -194,3 +194,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.selected_current_intertwine
```

### `TargetWardCalibration/ActualSelectedCurrent432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCurrent432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedCurrent432.lean
+++ b/src179/TargetWardCalibration/ActualSelectedCurrent432.lean
@@ -1,3 +1,3 @@
-import ActualSelectedCalibration432
+import TargetWardCalibration.ActualSelectedCalibration432
 import Mathlib.Analysis.Normed.Module.FiniteDimension
 
@@ -26,5 +26,5 @@
     (∑ t : Fin 2, (z t) • EuclideanSpace.single t 1) = z r
   rw [map_sum]
-  simp [EuclideanSpace.single_apply,smul_eq_mul]
+  simp [smul_eq_mul]
 
 theorem planeMap_matrix (B : Transfer) : planeMap (planeMatrix B) = B := by
@@ -43,10 +43,10 @@
     planeMatrix (planeMap M) = M := by
   ext r t
-  simp [planeMatrix,planeMap_apply,EuclideanSpace.single_apply]
+  simp [planeMatrix,planeMap_apply]
 
 def planeMapLinear : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Transfer where
   toFun := planeMap
   map_add' := by intro M N; ext z r; simp [planeMap_apply,add_mul,Finset.sum_add_distrib]
-  map_smul' := by intro c M; ext z r; simp [planeMap_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
+  map_smul' := by intro c M; ext z r; simp [planeMap_apply,Matrix.smul_apply,smul_eq_mul,mul_add,mul_assoc]
 
 theorem planeMap_continuous : Continuous planeMap := planeMapLinear.continuous_of_finiteDimensional
@@ -57,5 +57,5 @@
   have h : Tendsto (fun j => (EuclideanSpace.equiv (Fin 2) ℂ) (z j))
       atTop (𝓝 ((EuclideanSpace.equiv (Fin 2) ℂ) z₀)) := tendsto_pi_nhds.mpr H
-  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
+  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
     ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.tendsto _).comp h
 
@@ -65,5 +65,5 @@
   have hm : Tendsto (fun j => planeMatrix (B j)) atTop (𝓝 M) :=
     tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr (H r)
-  simpa only [Function.comp_apply,planeMap_matrix] using
+  simpa only [Function.comp_def,planeMap_matrix] using
     ((planeMap_continuous.tendsto M).comp hm)
 
@@ -79,9 +79,11 @@
       ∑ t, planeMatrix (B j) r t * y j t) atTop
       (𝓝 (((Real.sqrt L:ℝ):ℂ) * ∑ t, M r t * y₀ t)) :=
-    tendsto_const_nhds.mul (tendsto_finset_sum _ fun t _ => (hB r t).mul (hy t))
+    tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ => (hB r t).mul (hy t))
   have he : (fun j => ((Real.sqrt L:ℝ):ℂ) *
       ∑ t, planeMatrix (B j) r t * y j t) = fun j => z j r := by
     funext j
-    rw [h j,← planeMap_matrix (B j),PiLp.smul_apply,Complex.real_smul,planeMap_apply]
+    rw [h j,PiLp.smul_apply,Complex.real_smul]
+    congr 1
+    conv_rhs => rw [← planeMap_matrix (B j),planeMap_apply]
   rw [he] at hrow
   rw [PiLp.smul_apply,Complex.real_smul,planeMap_apply]
@@ -133,8 +135,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.planeMap_matrix
-#print axioms ChargeCalibration.plane_matrix_limit
-#print axioms ChargeCalibration.plane_transport_limit
-#print axioms ChargeCalibration.selected_coeff_nonzero
 
 namespace ChargeCalibration
@@ -214,5 +212,5 @@
         atTop (𝓝 (b (normalizerKey q 0))) := by
       simpa [normalizerKey,ActualSelectionInput.coordinate] using B (normalizerKey q 0)
-    simpa [selectedSpin,Function.comp_apply] using
+    simpa [selectedSpin,Function.comp_def] using
       ((Complex.continuous_re.tendsto _).comp h)
   · intro q
@@ -220,5 +218,5 @@
         atTop (𝓝 (b (normalizerKey q 1))) := by
       simpa [normalizerKey,ActualSelectionInput.coordinate] using B (normalizerKey q 1)
-    simpa [selectedCurv,Function.comp_apply] using
+    simpa [selectedCurv,Function.comp_def] using
       ((Complex.continuous_re.tendsto _).comp h)
 
@@ -239,5 +237,6 @@
     (B : SelectedCurrentConvergence A b j) (q : ℕ) :
     selectedCoeff b q = Real.sqrt k.L • planeMap (selectedTransportMatrix b q) (selectedCoeff b (q+1)) := by
-  apply plane_transport_limit _ (B.matrix q)
+  apply plane_transport_limit (z := fun n => A.physical.coeff (j n) q)
+    (y := fun n => A.physical.coeff (j n) (q+1)) _ (B.matrix q)
   · intro r
     exact ((EuclideanSpace.proj (𝕜:=ℂ) r).continuous.tendsto _).comp (B.coeff q)
@@ -262,9 +261,9 @@
       intro q
       obtain ⟨d,hd,h⟩ := H.spin_floor q
-      exact hd.trans_le (le_of_tendsto (B.spin q) (Eventually.of_forall fun n => h (j n))))
+      exact hd.trans_le (ge_of_tendsto (B.spin q) (Eventually.of_forall fun n => h (j n))))
     (by
       intro q
       obtain ⟨d,hd,h⟩ := H.curv_floor q
-      exact hd.trans_le (le_of_tendsto (B.curv q) (Eventually.of_forall fun n => h (j n))))
+      exact hd.trans_le (ge_of_tendsto (B.curv q) (Eventually.of_forall fun n => h (j n))))
     (by intro q; simpa [A.same_mesh] using A.physical.spacing 0 q)
     (selected_current_transport B)
@@ -286,7 +285,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.selectedCurrentConvergence
-#print axioms ChargeCalibration.selected_current_transport
-#print axioms ChargeCalibration.selectedActualChain
 
 namespace ChargeCalibration
@@ -326,5 +322,7 @@
   induction q with
   | zero => rfl
-  | succ q ih => simp only [ActualRestrictedCurrent.coeff,reindexRestricted,ih]
+  | succ q ih =>
+    rw [ActualRestrictedCurrent.coeff,ih]
+    rfl
 
 /-- Final actual chain binding: the current used in WardResiduals
@@ -346,5 +344,7 @@
         selectedCoeff b q := by
       unfold selectedActualChain selectedChain
-      exact columnOfDirection _ _ _ _ _ _ _ _
+      exact columnOfDirection (selectedCoeff b q)
+        (selected_coeff_nonzero _ _ _ (selected_current_unit B) (selected_current_transport B) q)
+        _ _ _ _ _ _
     rw [he]
     simpa only [reindexRestricted_coeff] using B.coeff q
@@ -356,4 +356,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.reindexRestricted_coeff
-#print axioms ChargeCalibration.selectedCurrentBinding
```

### `TargetWardCalibration/ActualSelectedExperiment432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedExperiment432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSelectedExperiment432.lean
+++ b/src179/TargetWardCalibration/ActualSelectedExperiment432.lean
@@ -1,5 +1,5 @@
-import ActualSelectedColumns432
-import ActualAvailable432
-import ActualUniformPanelCosts432
+import TargetWardCalibration.ActualSelectedColumns432
+import TargetWardCalibration.ActualAvailable432
+import TargetWardCalibration.ActualUniformPanelCosts432
 
 /-! Assemble the literal experiment after the ONE counted selection.
@@ -37,5 +37,7 @@
 readings are already the actual fixed Gaussian integrals. -/
 structure ActualUniformCellCost (d : Cell) where
-  C P H : ℝ
+  C : ℝ
+  P : ℝ
+  H : ℝ
   e : ℕ → ℝ
   C_nonneg : 0 ≤ C
@@ -124,5 +126,6 @@
   ward := by
     intro q hq
-    simpa only [selectedCurrentBinding,reindexRestricted_coeff] using E.ward q hq
+    simpa only [selectedCurrentBinding,selectedActualChain,selectedChain,frameOfColumn,
+      reindexRestricted_coeff] using E.ward q hq
   mass := selectedMassRead A b j B d.z W m _ E.mass_contact E.mass_cost
 
@@ -130,6 +133,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.selectedMassRead
-#print axioms ChargeCalibration.selectedExperiment
 
 namespace ChargeCalibration
@@ -148,5 +149,5 @@
   bound : SelectedCoordinate F.mass.n → ℝ
   bounded : ∀ t, ∀ᶠ n in atTop, ‖data.coordinate n t‖ ≤ bound t
-  algebra : ∀ b (j : ℕ → ℕ), StrictMono j →
+  algebra : ∀ (b : SelectedCoordinate F.mass.n → ℂ) (j : ℕ → ℕ), StrictMono j →
     (B : ∀ t, Tendsto (fun n => data.coordinate (j n) t) atTop (𝓝 (b t))) →
       ∃ (a m : ℝ) (l : ℕ → ℕ) (Θ : Stress) (hl : StrictMono l), 0 < a ∧
@@ -200,5 +201,5 @@
     (dense : GoodApproaches (fam := fam) E) (cont : LocalLimitContinuation S) :
     EnergyGrowth S := by
-  apply actual_energyGrowth hn hb hv _ dense cont
+  apply actual_energyGrowth (M := M) (ν := ν) hn hb hv _ dense cont
   intro k
   obtain ⟨d,F,cost,hν,H⟩ := src k
@@ -208,4 +209,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.availableOn_of_original_cell
-#print axioms ChargeCalibration.actual_energyGrowth_from_original
```

### `TargetWardCalibration/ActualSeparatedDiagonal432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedDiagonal432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedDiagonal432.lean
+++ b/src179/TargetWardCalibration/ActualSeparatedDiagonal432.lean
@@ -1,4 +1,4 @@
-import ActualCalibrationBumps432
-import ActualSeparatedRGSweep432
+import TargetWardCalibration.ActualCalibrationBumps432
+import TargetWardCalibration.ActualSeparatedRGSweep432
 
 /-! Evaluated Products §5 cross-group contact vanishes exactly.
@@ -39,5 +39,5 @@
 theorem finite_diagonal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
     (f : ι → Test) (D : ι → List (Fin 4)) (i j : ι)
-    (hij : i≠j) (h : Disjoint (tsupport (f i)) (tsupport (f j))) (x : E4) :
+    (_hij : i≠j) (h : Disjoint (tsupport (f i)) (tsupport (f j))) (x : E4) :
     (∏ i, profile (D i) (f i) x)=0 := by
   have ht := two_profile_diagonal_zero (D i) (D j) (f i) (f j) h x
@@ -70,6 +70,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.all_profile_support
-#print axioms ChargeCalibration.finite_diagonal_zero
-#print axioms ChargeCalibration.evaluated_field_lift_zero
-#print axioms ChargeCalibration.evaluated_scalar_lift_zero
```

### `TargetWardCalibration/ActualSeparatedRGSweep432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedRGSweep432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSeparatedRGSweep432.lean
+++ b/src179/TargetWardCalibration/ActualSeparatedRGSweep432.lean
@@ -1,3 +1,3 @@
-import ActualRootedScalarExtraction432
+import TargetWardCalibration.ActualRootedScalarExtraction432
 import Mathlib.Tactic
 
@@ -8,5 +8,5 @@
 q-reference terminal singletons and extract at each output root. -/
 namespace ChargeCalibration
-open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap
+open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap GoT
 open scoped BigOperators
 noncomputable section
@@ -206,8 +206,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.holonomy_eq_of_path_agreement
-#print axioms ChargeCalibration.terminal_field_sum
-#print axioms ChargeCalibration.exact_record_split
-#print axioms ChargeCalibration.separatedSweep
 
 namespace ChargeCalibration
@@ -241,15 +237,22 @@
     simp only [rootedPayload,List.map_cons,List.sum_cons] at ih ⊢
     by_cases hc : r.extracted=0
-    · simp [residualRecords,hc,rootedPayload,map_add]
-      rw [← ih]
-    · have he := exact_record_split r U
+    · have hres : residualRecords (r::R) = r :: residualRecords R := by
+        simp [residualRecords,hc]
+      rw [hres]
+      simp only [List.map_cons,List.sum_cons,hc,ite_self,zero_add]
+      rw [ih]
+      abel
+    · have hres : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
+        simp [residualRecords,hc]
+      have he := exact_record_split r U
+      rw [hres]
+      simp only [List.map_cons,List.sum_cons]
       by_cases hr : r.labels=B ∧ r.root=o
-      · simp [residualRecords,hc,rootedPayload,RootedOutputRecord.regularRecord,
-          RootedOutputRecord.exceptionalRecord,hr,map_add]
-        change r.input U + rootedPayload R B o U = _
-        rw [he,ih]
+      · rw [if_pos hr,if_pos hr,if_pos (show r.regularRecord.labels = B ∧ r.regularRecord.root = o from hr),
+          if_pos (show r.exceptionalRecord.labels = B ∧ r.exceptionalRecord.root = o from hr),map_add,he,ih]
         abel
-      · simp [residualRecords,hc,rootedPayload,RootedOutputRecord.regularRecord,
-          RootedOutputRecord.exceptionalRecord,hr]
+      · rw [if_neg hr,if_neg hr,if_neg (show ¬(r.regularRecord.labels = B ∧ r.regularRecord.root = o) from hr),
+          if_neg (show ¬(r.exceptionalRecord.labels = B ∧ r.exceptionalRecord.root = o) from hr),
+          zero_add,zero_add,zero_add,zero_add]
         exact ih
 
@@ -257,3 +260,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.rooted_extraction_exact
```

### `TargetWardCalibration/ActualShortResidualRows432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualShortResidualRows432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualShortResidualRows432.lean
+++ b/src179/TargetWardCalibration/ActualShortResidualRows432.lean
@@ -1,4 +1,4 @@
-import ActualSelectedCalibration432
-import ActualUniformPanelCosts432
+import TargetWardCalibration.ActualSelectedCalibration432
+import TargetWardCalibration.ActualUniformPanelCosts432
 import Mathlib.Tactic
 
@@ -27,5 +27,5 @@
 
 theorem nested_residual_bound {x x01 x23 c4 c01 c23 : ℂ} {R κ : ℝ}
-    (hR : 0 ≤ R) (hκ : 0 ≤ κ)
+    (hR : 0 ≤ R) (_hκ : 0 ≤ κ)
     (hc01 : ‖c01‖≤R) (hc23 : ‖c23‖≤R)
     (h01 : ‖pairResidual x01 c01‖≤κ) (h23 : ‖pairResidual x23 c23‖≤κ)
@@ -36,5 +36,5 @@
     _ ≤ ‖nestedResidual x x01 x23 c4 c01 c23‖+
         ‖c01*pairResidual x23 c23‖+‖c23*pairResidual x01 c01‖ :=
-      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
+      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
     _ ≤ κ+R*κ+R*κ := by
       simp only [norm_mul]
@@ -77,6 +77,7 @@
   have hq2 : Q^2=(L^(2/5:ℝ))^q := by
     unfold Q
-    rw [← mul_pow,← Real.rpow_add (zero_lt_one.trans hL)]
-    congr 1 <;> ring
+    rw [pow_two,← mul_pow,← Real.rpow_add (zero_lt_one.trans hL)]
+    congr 1
+    ring
   calc
     _ ≤ (1+2*(R*Q))*(P*Q*W/decay L q) := h
@@ -113,7 +114,7 @@
         (‖((u:ℂ)*c01-f01)*((v:ℂ)*c23)‖+
         ‖f01*((v:ℂ)*c23-f23)‖) :=
-      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
+      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
     _ ≤ ε+ (ε*(R+ε)+R*ε) := by
-      simp only [norm_mul]
+      rw [norm_mul ((u:ℂ)*c01-f01),norm_mul f01]
       exact add_le_add h4 (add_le_add (mul_le_mul h01 h23b (norm_nonneg _) he)
         (mul_le_mul hf01 h23 (norm_nonneg _) hR))
@@ -123,5 +124,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.nested_residual_bound
-#print axioms ChargeCalibration.nested_subpower_word_bound
-#print axioms ChargeCalibration.nested_free_comparison
```

### `TargetWardCalibration/ActualSmallCellGeometry432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSmallCellGeometry432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSmallCellGeometry432.lean
+++ b/src179/TargetWardCalibration/ActualSmallCellGeometry432.lean
@@ -1,4 +1,4 @@
-import ActualCalibrationBumps432
-import ActualMassContact432
+import TargetWardCalibration.ActualCalibrationBumps432
+import TargetWardCalibration.ActualMassContact432
 
 /-! Actual fixed geometry for Vacuum §6(19),(20): choose the
@@ -13,13 +13,13 @@
 theorem standard_zone_radius (p : CalibrationProfile) :
     standardZone p ⊆ closedBall (0:E4) 17 := by
-  cases hp : p with
+  cases p with
   | gp =>
     exact closedBall_subset_closedBall (by norm_num)
   | _ =>
     intro x hx
-    have h := standardZone_to_center p (by simp [hp]) hx
+    have h := standardZone_to_center _ trivial hx
     have ht := dist_triangle x calibrationCenter (0:E4)
-    rw [dist_zero_right,calibrationCenter_norm] at ht
-    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp h])
+    rw [dist_zero_right,dist_zero_right,calibrationCenter_norm] at ht
+    exact mem_closedBall.mpr (by rw [dist_zero_right]; linarith [mem_closedBall.mp h])
 
 theorem scaled_cell_radius (a : ℝ) (ha : 0<a) (p : CalibrationProfile) :
@@ -94,8 +94,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.scaled_cell_radius
-#print axioms ChargeCalibration.actual_q_cell
-#print axioms ChargeCalibration.fixedMass_separated
-#print axioms ChargeCalibration.fixedMass_g_integral_re
 
 namespace ChargeCalibration
@@ -119,5 +115,5 @@
 contains every coordinate of every point in the radius ell/4
 ball with a uniform margin ell/8 from both faces. -/
-theorem centered_link_cell_margin (ell a x : ℝ) (he : 0<ell) (ha : 0<a)
+theorem centered_link_cell_margin (ell a x : ℝ) (_he : 0<ell) (ha : 0<a)
     (hmesh : a≤ell/4) (hx : |x|≤ell/4) :
     -ell/2+a/2+ell/8≤x ∧ x≤ell/2+a/2-ell/8 := by
@@ -128,4 +124,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.odd_ratio_link_plane
-#print axioms ChargeCalibration.centered_link_cell_margin
```

### `TargetWardCalibration/ActualSourceRestriction432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualSourceRestriction432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualSourceRestriction432.lean
+++ b/src179/TargetWardCalibration/ActualSourceRestriction432.lean
@@ -1,3 +1,3 @@
-import ActualSeparatedRGSweep432
+import TargetWardCalibration.ActualSeparatedRGSweep432
 
 /-! Actual source restriction is chronological and label-wise.
@@ -22,5 +22,7 @@
   induction R with
   | nil => simp [unionLabels]
-  | cons r R ih => simp [unionLabels,Finset.union_subset_iff,ih]
+  | cons r R ih =>
+    simp only [unionLabels,List.foldr_cons,Finset.union_subset_iff,List.mem_cons,forall_eq_or_imp]
+    exact and_congr_right fun _ => ih
 
 theorem restrict_union_inputs {n : ℕ} (B : Finset ℕ) (R : List (RootedOutputRecord n)) :
@@ -45,7 +47,44 @@
   | nil => rfl
   | cons r R ih =>
-    by_cases h : r.labels⊆B <;> by_cases hz : r.extracted=0 <;>
-      simp [restrictRecords,residualRecords,h,hz,RootedOutputRecord.regularRecord,
-        RootedOutputRecord.exceptionalRecord,ih]
+    by_cases h : r.labels⊆B <;> by_cases hz : r.extracted=0
+    · have hf : restrictRecords B (r::R) = r :: restrictRecords B R := by
+        simp [restrictRecords,h]
+      have hr : residualRecords (r::R) = r :: residualRecords R := by
+        simp [residualRecords,hz]
+      rw [hf,hr]
+      have hres : residualRecords (r :: restrictRecords B R) = r :: residualRecords (restrictRecords B R) := by
+        simp [residualRecords,hz]
+      have hfil : restrictRecords B (r :: residualRecords R) = r :: restrictRecords B (residualRecords R) := by
+        simp [restrictRecords,h]
+      rw [hres,hfil,ih]
+    · have hf : restrictRecords B (r::R) = r :: restrictRecords B R := by
+        simp [restrictRecords,h]
+      have hr : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
+        simp [residualRecords,hz]
+      rw [hf,hr]
+      have hres : residualRecords (r :: restrictRecords B R) =
+          r.regularRecord :: r.exceptionalRecord :: residualRecords (restrictRecords B R) := by
+        simp [residualRecords,hz]
+      have hfil : restrictRecords B (r.regularRecord :: r.exceptionalRecord :: residualRecords R) =
+          r.regularRecord :: r.exceptionalRecord :: restrictRecords B (residualRecords R) := by
+        simp [restrictRecords,RootedOutputRecord.regularRecord,RootedOutputRecord.exceptionalRecord,h]
+      rw [hres,hfil,ih]
+    · have hf : restrictRecords B (r::R) = restrictRecords B R := by
+        simp [restrictRecords,h]
+      have hr : residualRecords (r::R) = r :: residualRecords R := by
+        simp [residualRecords,hz]
+      rw [hf,hr]
+      have hfil : restrictRecords B (r :: residualRecords R) = restrictRecords B (residualRecords R) := by
+        simp [restrictRecords,h]
+      rw [hfil,ih]
+    · have hf : restrictRecords B (r::R) = restrictRecords B R := by
+        simp [restrictRecords,h]
+      have hr : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
+        simp [residualRecords,hz]
+      rw [hf,hr]
+      have hfil : restrictRecords B (r.regularRecord :: r.exceptionalRecord :: residualRecords R) =
+          restrictRecords B (residualRecords R) := by
+        simp [restrictRecords,RootedOutputRecord.regularRecord,RootedOutputRecord.exceptionalRecord,h]
+      rw [hfil,ih]
 
 /-- The finite connected output roster is indexed by actual marked
@@ -76,7 +115,15 @@
   | succ d ih =>
     rw [separatedSweep,separatedSweep]
-    have he : s+1+d=s+(d+1) := by omega
-    cases he
-    rw [ih,step_restrict A H]
+    have harg : (by simpa only [show s+1+d=s+(d+1) by omega] using restrictRecords B R :
+        List (RootedOutputRecord (tr.size i (s+1+d)))) =
+        restrictRecords B (by simpa only [show s+1+d=s+(d+1) by omega] using R) := by
+      have htr : ∀ {m₁ m₂ : ℕ} (hm : List (RootedOutputRecord (tr.size i m₁)) =
+          List (RootedOutputRecord (tr.size i m₂)))
+          (h1 : m₁ = m₂) (X : List (RootedOutputRecord (tr.size i m₂))),
+          hm.mpr (restrictRecords B X) = restrictRecords B (hm.mpr X) := by
+        rintro m₁ _ hm rfl X
+        rfl
+      exact htr _ (by omega) R
+    rw [harg,ih,step_restrict A H]
 
 /-- Rooted scalar extraction is unchanged for a retained label
@@ -88,7 +135,8 @@
   rw [List.filter_filter]
   congr 2
-  funext r
+  apply List.filter_congr
+  intro r _
   by_cases hr : r.labels=B ∧ r.root=o
-  · simp [hr,hr.1,h]
+  · simp [hr,h]
   · simp [hr]
 
@@ -96,8 +144,4 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.unionLabels_subset
-#print axioms ChargeCalibration.residual_restrict
-#print axioms ChargeCalibration.sweep_restrict
-#print axioms ChargeCalibration.rootedScalar_restrict
 
 namespace ChargeCalibration
@@ -147,7 +191,8 @@
   | nil => rfl
   | cons t T ih =>
-    simp only [List.flatMap_cons,restrictRecords,List.filter_append] at *
-    change restrictRecords C t.out ++ restrictRecords C (T.flatMap ConnectedInstruction.out) = _
-    rw [instruction_out_restrict,ih]
+    have hsplit : restrictRecords C (t.out ++ T.flatMap ConnectedInstruction.out) =
+        restrictRecords C t.out ++ restrictRecords C (T.flatMap ConnectedInstruction.out) :=
+      List.filter_append _ _
+    rw [List.flatMap_cons,hsplit,instruction_out_restrict,ih]
     cases h : instructionSubset C t <;> simp [h]
 
@@ -155,3 +200,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.instruction_roster_restrict
```

### `TargetWardCalibration/ActualStressStencil432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualStressStencil432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualStressStencil432.lean
+++ b/src179/TargetWardCalibration/ActualStressStencil432.lean
@@ -8,5 +8,5 @@
 Wilson difference are exactly those already used by Fields.polyAt. -/
 noncomputable section
-open scoped BigOperators Matrix
+open scoped BigOperators Matrix ComplexConjugate
 open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
 
@@ -56,5 +56,6 @@
     apply Complex.ext<;>
     norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
-      Complex.mul_re,Complex.mul_im,Matrix.smul_apply] <;>linarith
+      Complex.mul_re,Complex.mul_im,Matrix.smul_apply,Fin.isValue,
+      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> linarith
 
 theorem adjMatrix_expand (u:SU2) (b:Fin 3):
@@ -62,5 +63,8 @@
   rw [skew_trace_expand _ (adjMatrix_skew _ _) (adjMatrix_tr _ _)]
   apply Finset.sum_congr rfl;intro a _
-  simp [adjColor,adjMatrix,mul_assoc]
+  congr 1
+  simp only [adjColor,adjMatrix,mul_assoc]
+  push_cast
+  ring
 
 /-- Exact column orthogonality of actual adjColor, from trace
@@ -78,7 +82,17 @@
   rw [adjMatrix_expand,adjMatrix_expand,Finset.sum_mul_sum] at htr
   simp only [smul_mul_assoc,mul_smul_comm,smul_smul,traceReal,Matrix.trace_sum,
-    Matrix.trace_smul,map_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
+    Matrix.trace_smul,smul_eq_mul,Complex.re_sum,
+    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
+    zero_mul,mul_zero,add_zero,sub_zero]
     at htr
-  simp_rw [←traceReal,basisTrace] at htr
+  have hbt : ∀ a d : Fin 3, (Matrix.trace (colorBasis a * colorBasis d)).re =
+      if a = d then -2 else 0 := fun a d => basisTrace a d
+  simp_rw [hbt] at htr
+  have hhtr : (∑ a : Fin 3, ∑ d : Fin 3, adjColor u a b * adjColor u d c *
+      (if a = d then (-2 : ℝ) else 0)) = if b = c then (-2 : ℝ) else 0 := by
+    convert htr using 1
+    apply Finset.sum_congr rfl; intro a _
+    apply Finset.sum_congr rfl; intro d _
+    ring
   have e: (∑ a:Fin 3,∑ d:Fin 3,adjColor u a b*adjColor u d c*
       (if a=d then (-2:ℝ) else 0))=(-2:ℝ)*∑a:Fin 3,adjColor u a b*adjColor u a c:=by
@@ -90,6 +104,6 @@
     · intro d _ hd;simp [Ne.symm hd]
     · simp
-  rw [e,basisTrace] at htr
-  split_ifs at htr ⊢<;>linarith
+  rw [e] at hhtr
+  split_ifs at hhtr ⊢<;>linarith
 
 def colorDotRaw (l r:Letter):Raw:=
@@ -105,9 +119,11 @@
   · intro U
     unfold colorDotRaw
-    simp only [map_sum,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
+    simp only [map_sum,map_mul,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
       turn,FreeAlgebra.lift_ι_apply]
     simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
     rw [Finset.sum_comm]
-    simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
+    conv_lhs =>
+      arg 2; ext b
+      rw [Finset.sum_comm]
     -- Two slot color matrices contract exactly into the Kronecker
     -- delta; FreeAlgebra preserves the original slot order.
@@ -115,5 +131,6 @@
         if b=c then 1 else 0:=by
       intro b c
-      exact_mod_cast (adjColor_col U b c)
+      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
+        Complex.ofReal_one, Complex.ofReal_zero] using congrArg Complex.ofReal (adjColor_col U b c)
     simp_rw [←Finset.sum_smul,e]
     simp
@@ -151,7 +168,4 @@
     exact Submodule.smul_mem _ _ (scalarFermionRaw_dim α β μ)
 
-#print axioms ChargeCalibration.adjColor_col
-#print axioms ChargeCalibration.colorDotRaw_dim
-#print axioms ChargeCalibration.scalarV4Raw_dim
 end ChargeCalibration
 
@@ -166,5 +180,5 @@
     have he:(l.weight:ℝ)+(r.weight:ℝ)=8:=by exact_mod_cast hw
     linarith
-  rw [ew,show (-4:ℝ)=-(4:ℕ:ℝ) by norm_num,Real.rpow_neg ha.le,Real.rpow_natCast]
+  rw [ew,show (-4:ℝ)=-((4:ℕ):ℝ) by norm_num,Real.rpow_neg ha.le,Real.rpow_natCast]
   push_cast
   exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast ha.ne'))
@@ -180,5 +194,5 @@
   simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
     map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm,smul_smul]
-  rw [physicalWeight_cancel a ha l r hw,one_smul]
+  rw [mul_comm (((a^(-(r.weight:ℝ)/2):ℝ):ℂ)),physicalWeight_cancel a ha l r hw,one_smul]
 
 theorem magnetic_colorDot_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n)
@@ -194,5 +208,5 @@
     Magnetic.polyAt,AlgHom.comp_apply,map_mul,FreeAlgebra.lift_ι_apply,map_smul,
     smul_mul_assoc,mul_smul_comm,smul_smul]
-  rw [physicalWeight_cancel a ha l r hw,one_smul]
+  rw [mul_comm (((a^(-(r.weight:ℝ)/2):ℝ):ℂ)),physicalWeight_cancel a ha l r hw,one_smul]
 
 theorem plain_gauge_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n) (x:Site n)
@@ -226,5 +240,5 @@
     rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at cv
     omega
-  simp [wilsonDiff,shift,h,Matrix.star_apply]
+  simp [wilsonDiff,shift,h.symm,Matrix.star_apply]
 
 def completeScalarV4 (f:Fin 4→Fin 4→Fin 4→Fin 4→ℂ) (k:Fin 4→Fin 4→Fin 4→ℂ)
@@ -236,7 +250,3 @@
   scalarV4Raw_dim _ _
 
-#print axioms ChargeCalibration.physicalWeight_cancel
-#print axioms ChargeCalibration.plain_colorDot_units
-#print axioms ChargeCalibration.magnetic_colorDot_units
-#print axioms ChargeCalibration.wilsonDiff_same_site_zero
 end ChargeCalibration
```

### `TargetWardCalibration/ActualTraceRecentering432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualTraceRecentering432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualTraceRecentering432.lean
+++ b/src179/TargetWardCalibration/ActualTraceRecentering432.lean
@@ -82,5 +82,5 @@
   have hm:=on_disk S (Ioo_subset_Icc_self hδ)
   have hd:=((hC i N).1.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).hasDerivAt.real_of_complex
-  have hs:(fun t=>(fam.tr t).β i N)=ᶠ [𝓝 δ] (fun t:ℝ=>(S.b i N t).re):=by
+  have hs:(fun t=>(fam.tr t).β i N)=ᶠ[𝓝 δ] (fun t:ℝ=>(S.b i N t).re):=by
     filter_upwards [Icc_mem_nhds hδ.1 hδ.2] with t ht
     rw [S.b_eq i N t ht,Complex.ofReal_re]
@@ -108,11 +108,7 @@
   rw [Real.norm_eq_abs,show x l+slopeFactor*speed fam δ i (k l)=
       speed fam δ i (k l)*(x l/speed fam δ i (k l)+slopeFactor) by
-      field_simp [hz l] <;> ring,abs_mul]
+      field_simp [hz l],abs_mul]
   exact mul_le_mul_of_nonneg_right (hupper δ hδ i (k l)) (abs_nonneg _)
 
-#print axioms ChargeCalibration.recentered_rows
-#print axioms ChargeCalibration.traceFromContrast
-#print axioms ChargeCalibration.speed_upper
-#print axioms ChargeCalibration.coefficient_from_ratio
 end ChargeCalibration
 
@@ -136,6 +132,7 @@
 theorem scalarTrace_sum (Q:Raw) (hQ:Q∈polyDim 8) (x b:ℝ):
     (∑μ,(scalarTraceStencil Q hQ x b).T μ μ)=Q:=by
-  simp [scalarTraceStencil,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
-    nsmul_eq_smul_cast] <;> module
+  simp only [scalarTraceStencil, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
+  rw [← Nat.cast_smul_eq_nsmul ℂ 4, ← smul_assoc]
+  norm_num
 
 /-- Actual readField is real-linear on Raw physical insertions:
@@ -164,6 +161,7 @@
     stressDifference tr i N ((scalarTraceStencil Q hQ x b).T μ μ)=
       (1/4:ℝ)*stressDifference tr i N Q:=by
-  simp only [scalarTraceStencil,if_pos rfl]
-  exact stressDifference_real_smul tr i N (1/4) Q
+  simp only [scalarTraceStencil, ↓reduceIte]
+  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
+    stressDifference_real_smul tr i N (1/4) Q
 
 /-- Direct sufficient source: one actual raw scalar trace and its
@@ -173,5 +171,6 @@
   Q:ℕ→Raw
   dim:∀l,Q l∈polyDim 8
-  x b:ℕ→ℝ
+  x:ℕ→ℝ
+  b:ℕ→ℝ
   matching:Tendsto (fun l=>x l+slopeFactor*speed fam δ i (k l)) atTop (𝓝 0)
   contrast:Tendsto (fun l=>
@@ -196,6 +195,3 @@
       exact H.total.const_mul _ }
 
-#print axioms ChargeCalibration.scalarTrace_sum
-#print axioms ChargeCalibration.scalarTrace_diagonal
-#print axioms ChargeCalibration.latticeTraceFromScalar
 end ChargeCalibration
```

### `TargetWardCalibration/ActualUniformColumnChain432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformColumnChain432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformColumnChain432.lean
+++ b/src179/TargetWardCalibration/ActualUniformColumnChain432.lean
@@ -38,5 +38,7 @@
 structure ActualCurrentChain (History : Type*) (L : ℝ) where
   coeff : History → ℕ → Plane
-  mesh spin curvature : History → ℕ → ℝ
+  mesh : History → ℕ → ℝ
+  spin : History → ℕ → ℝ
+  curvature : History → ℕ → ℝ
   step : History → ℕ → Transfer
   nonzero : ∀ H q, coeff H q ≠ 0
@@ -50,5 +52,5 @@
   late_uniform : ∀ ε > 0, ∃ J, ∀ H q, J ≤ q →
     ‖step H q-ContinuousLinearMap.id ℂ Plane‖ ≤ ε
-  spin_uniform : ∀ ν > 0, ∃ C > 0, ∀ H q,
+  spin_uniform : ∀ (ν : ℝ), 0 < ν → ∃ C > 0, ∀ H q,
     (curvature H q)^2*(spin H q)^2 ≤ C*(L^ν)^q
 
@@ -71,8 +73,8 @@
 theorem commonCosts_of_actual_chain {History : Type*} {L ν : ℝ}
     (hL : 1 < L) (hν : 0 < ν) (A : ActualCurrentChain History L) :
-    ∃ k : Costs, k.L=L ∧ k.ν=ν ∧ ∀ H : History, Nonempty (Chain k) := by
-  have hλ : 1 < L^ν := Real.one_lt_rpow hL hν
+    ∃ k : Costs, k.L=L ∧ k.ν=ν ∧ ∀ _ : History, Nonempty (Chain k) := by
+  have hlam : 1 < L^ν := Real.one_lt_rpow hL hν
   have htol : 0 < Real.sqrt (L^ν)-1 := by
-    nlinarith [Real.sq_sqrt (zero_le_one.trans hλ.le),Real.sqrt_nonneg (L^ν)]
+    nlinarith [Real.sq_sqrt (zero_le_one.trans hlam.le),Real.sqrt_nonneg (L^ν)]
   obtain ⟨J,hJ⟩ := A.late_uniform _ htol
   choose B hB using A.fixed_step_bound
@@ -83,5 +85,5 @@
       Finset.sum_nonneg fun q _ => zero_le_one.trans (hB q).1
     linarith
-  have hU : ∀ H q, q<J → ‖A.step H q‖² ≤ U := by
+  have hU : ∀ H q, q<J → ‖A.step H q‖^2 ≤ U := by
     intro H q hq
     apply ((hB q).2 H).trans
@@ -108,4 +110,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.columnOfDirection
-#print axioms ChargeCalibration.commonCosts_of_actual_chain
```

### `TargetWardCalibration/ActualUniformPanelCosts432.lean`

Origin: `origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformPanelCosts432.lean`

```diff
--- a/origin/main:n1/research/native_referee_source_packet227_20261231/ActualUniformPanelCosts432.lean
+++ b/src179/TargetWardCalibration/ActualUniformPanelCosts432.lean
@@ -1,3 +1,3 @@
-import ActualScalarPanel432
+import TargetWardCalibration.ActualScalarPanel432
 import Mathlib.Tactic
 
@@ -13,11 +13,11 @@
 theorem zTemplate_coeff_bound (μ : Fin 4) :
     ‖-(gammaSpin μ * (-chargeSpin)) 0 3‖ ≤ 1 := by
-  fin_cases μ <;> norm_num [gammaSpin,chargeSpin_literal,Matrix.mul_apply,
-    Fin.sum_univ_succ,norm_neg,Complex.norm_I]
+  fin_cases μ <;> simp [gammaSpin,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,
+    Fin.sum_univ_succ,Fin.isValue]
 
 theorem nestedTemplate_coeff_bound (k l : CurrentKind)
     (j : Fin (nestedTemplate k l).n) :
     ‖(nestedTemplate k l).coeff j‖ ≤ 1 := by
-  unfold nestedTemplate nestedCoeff
+  dsimp only [nestedTemplate,Function.comp_apply,nestedCoeff]
   split <;> simp
 
@@ -31,6 +31,6 @@
       _ = 32 := by norm_num [nestedTemplate,NestedIndex]
   cases r
-  · norm_num [readTemplate,divTemplate]
-  · norm_num [readTemplate,divTemplate]
+  · simp [readTemplate,divTemplate]; decide
+  · simp [readTemplate,divTemplate]; decide
   · calc
       _ ≤ ∑ _ : Fin 4,(1:ℝ) := Finset.sum_le_sum fun j _ => zTemplate_coeff_bound j
@@ -70,5 +70,5 @@
     ((L^(2/5:ℝ))^q)^2 = envelope L q := by
   rw [envelope,← pow_mul,← Real.rpow_mul_natCast hL]
-  congr 1 <;> push_cast <;> ring
+  congr 1; push_cast; ring
 
 /-- Exact prices/remainders chosen uniformly from the original
@@ -97,5 +97,5 @@
         apply mul_le_mul hA (mul_le_mul_of_nonneg_right hB (by positivity)) <;> positivity
       _ = _ := by
-        rw [← envelope_square L hL.le q]
+        rw [← envelope_square L (zero_le_one.trans hL.le) q]
         ring
   · simp only [templateExpansion]
@@ -106,5 +106,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.coeffSum_le
-#print axioms ChargeCalibration.rowScale_uniform
-#print axioms ChargeCalibration.estimates_of_uniform_word_bounds
```

## Verbatim Unified Diffs — Modified `research/` Dependencies

### `research/TargetFreeFlux/Base.lean`

Origin: `src173/TargetFreeFlux/Base.lean`

```diff
--- a/src173/TargetFreeFlux/Base.lean
+++ b/src179/research/TargetFreeFlux/Base.lean
@@ -1,97 +1,10 @@
 import GoT.Defs
+import LatticeGap.Limit
+import XuGap.ActualU1WilsonFrameU01
+import XuGap.ActualU2ChargeOrientation
+import XuGap.ActualU2SpinReality
 
-/-! Exact spin matrices (`gammaSpin`, `gradingSpin`, `spinJ`, `chargeSpin`) from
-`XuGap.ActualFiniteSU2OverlapU01`, the three spin-matrix identities from U01/U02,
-and the raw polynomial/profile definitions (`Letter`, `Factor`, `Raw`, `word`,
-`R4`, `profile`) from `LatticeGap.Fields` / `LatticeGap.Limit`. -/
-
-noncomputable section
-
-open scoped BigOperators ContDiff SchwartzMap Matrix
-open Complex Matrix GoT
-
-namespace XuGap.ActualFiniteSU2OverlapU01
-
-def gammaSpin : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
-  ![!![0,0,0,-I;0,0,-I,0;0,I,0,0;I,0,0,0],
-    !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0],
-    !![0,0,-I,0;0,0,0,I;I,0,0,0;0,-I,0,0],
-    !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]]
-
-def gradingSpin : Matrix (Fin 4) (Fin 4) ℂ :=
-  !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]
-
-def spinJ : Matrix (Fin 4) (Fin 4) ℂ :=
-  !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]
-
-def chargeSpin : Matrix (Fin 4) (Fin 4) ℂ := -spinJ * gradingSpin
-
-end XuGap.ActualFiniteSU2OverlapU01
-
-namespace XuGap.ActualU2ChargeOrientation
-open XuGap.ActualFiniteSU2OverlapU01
-
-theorem chargeSpin_literal : chargeSpin = !![(0:ℂ),-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
-  ext i j
-  fin_cases i <;> fin_cases j <;>
-    norm_num [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply, Fin.sum_univ_succ]
-
-end XuGap.ActualU2ChargeOrientation
-
-namespace XuGap.ActualU1WilsonFrameU01
-open XuGap.ActualFiniteSU2OverlapU01
-
-theorem grading_gamma (i : Fin 4) : gradingSpin * gammaSpin i = -(gammaSpin i * gradingSpin) := by
-  ext a b
-  fin_cases i <;> fin_cases a <;> fin_cases b <;>
-    norm_num [gradingSpin, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ]
-
-theorem gamma_sq (i : Fin 4) : gammaSpin i * gammaSpin i = 1 := by
-  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
-    simp [gammaSpin, Matrix.mul_apply, Fin.sum_univ_four, Complex.I_mul_I]
-
-private theorem gamma_cliff_lt (i j : Fin 4) (h : i < j) :
-    gammaSpin i * gammaSpin j = -(gammaSpin j * gammaSpin i) := by
-  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | (
-    ext a b
-    fin_cases a <;> fin_cases b <;>
-      simp [gammaSpin, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four, Complex.I_mul_I])
-
-theorem gamma_cliff (i j : Fin 4) (h : i ≠ j) :
-    gammaSpin i * gammaSpin j = -(gammaSpin j * gammaSpin i) := by
-  rcases lt_or_gt_of_ne h with hlt | hgt
-  · exact gamma_cliff_lt i j hlt
-  · have h2 := gamma_cliff_lt j i hgt
-    rw [h2, neg_neg]
-
-end XuGap.ActualU1WilsonFrameU01
-
-namespace XuGap.ActualU2SpinReality
-open XuGap.ActualFiniteSU2OverlapU01
-
-theorem gamma_transpose_spinJ (μ : Fin 4) : (gammaSpin μ)ᵀ * spinJ = spinJ * gammaSpin μ := by
-  ext a b
-  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
-    norm_num [gammaSpin, spinJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
-
-end XuGap.ActualU2SpinReality
-
-namespace LatticeGap
-
-inductive Letter
-  | curv (ds : List (Fin 4)) (ρ σ : Fin 4)
-  | gluino (ds : List (Fin 4)) (α : Fin 4)
-  deriving DecidableEq
-
-abbrev Factor := Letter × Fin 3
-
-abbrev Raw := FreeAlgebra ℂ Factor
-
-def word (l : List Factor) : Raw := (l.map (FreeAlgebra.ι ℂ)).prod
-
-abbrev R4 := Fin 4 → ℝ
-
-def profile (γ : List (Fin 4)) (f : Test) : Test :=
-  γ.foldr (fun μ h => LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (μ + 1) (1 : ℝ)) h) f
-
-end LatticeGap
+/-! Re-export module for `TargetFreeFlux` / `ChargeCalibration.Spin` so every
+type (`Letter`, `Factor`, `Raw`, `word`, `R4`, `profile`, `gammaSpin`,
+`gradingSpin`, `spinJ`, `chargeSpin`, `Test`, `E4`) resolves to the exact
+single upstream definition without duplicate declarations. -/
```

### `research/ChargeCalibration/Columns.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Columns.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Columns.lean
+++ b/src179/research/ChargeCalibration/Columns.lean
@@ -42,6 +42,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.vector_unit
-#print axioms ChargeCalibration.column_norm
-#print axioms ChargeCalibration.size_pos
-#print axioms ChargeCalibration.one_step
```

### `research/ChargeCalibration/Transport.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Transport.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Transport.lean
+++ b/src179/research/ChargeCalibration/Transport.lean
@@ -73,8 +73,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.loss_gt
-#print axioms ChargeCalibration.loss_pos
-#print axioms ChargeCalibration.ratio_pos
-#print axioms ChargeCalibration.initial_cost_pos
-#print axioms ChargeCalibration.late_cost
-#print axioms ChargeCalibration.cumulative_size
```

### `research/ChargeCalibration/Gain.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Gain.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Gain.lean
+++ b/src179/research/ChargeCalibration/Gain.lean
@@ -27,5 +27,4 @@
   unfold size gain
   field_simp
-  ring
 
 variable {k : Costs} (p : Chain k) (q : ℕ)
@@ -65,8 +64,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.base_gt
-#print axioms ChargeCalibration.lower_pos
-#print axioms ChargeCalibration.loss_pair
-#print axioms ChargeCalibration.size_gain
-#print axioms ChargeCalibration.gain_floor
-#print axioms ChargeCalibration.calibrated_lower
```

### `research/ChargeCalibration/Words.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Words.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Words.lean
+++ b/src179/research/ChargeCalibration/Words.lean
@@ -51,10 +51,5 @@
   apply le_of_eq
   field_simp
-  ring
 
 end ChargeCalibration
 
-#print axioms ChargeCalibration.read_error
-#print axioms ChargeCalibration.scaled_sum
-#print axioms ChargeCalibration.power_split
-#print axioms ChargeCalibration.absorb
```

### `research/ChargeCalibration/Comparison.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Comparison.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Comparison.lean
+++ b/src179/research/ChargeCalibration/Comparison.lean
@@ -42,5 +42,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.cell_error
-#print axioms ChargeCalibration.wick_error
-#print axioms ChargeCalibration.resolved_error
```

### `research/ChargeCalibration/Panel.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Panel.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Panel.lean
+++ b/src179/research/ChargeCalibration/Panel.lean
@@ -43,4 +43,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.panel_error
-#print axioms ChargeCalibration.mass_bound
```

### `research/ChargeCalibration/Cell.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Cell.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Cell.lean
+++ b/src179/research/ChargeCalibration/Cell.lean
@@ -67,7 +67,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.cutoff_exists
-#print axioms ChargeCalibration.toll_nonneg
-#print axioms ChargeCalibration.overhead_pos
-#print axioms ChargeCalibration.admitted
-#print axioms ChargeCalibration.select_level
```

### `research/ChargeCalibration/FiniteScale.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FiniteScale.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FiniteScale.lean
+++ b/src179/research/ChargeCalibration/FiniteScale.lean
@@ -46,7 +46,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.level_comparison
-#print axioms ChargeCalibration.level_lower
-#print axioms ChargeCalibration.finite_scale
-#print axioms ChargeCalibration.weighted_lower
-#print axioms ChargeCalibration.action_pos
```

### `research/ChargeCalibration/Adaptive.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Adaptive.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Adaptive.lean
+++ b/src179/research/ChargeCalibration/Adaptive.lean
@@ -36,5 +36,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.weight_one
-#print axioms ChargeCalibration.allowance_nonneg
-#print axioms ChargeCalibration.cell_bound
```

### `research/ChargeCalibration/Enlarge.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Enlarge.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Enlarge.lean
+++ b/src179/research/ChargeCalibration/Enlarge.lean
@@ -40,7 +40,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.enlarge_term
-#print axioms ChargeCalibration.enlarge_row
-#print axioms ChargeCalibration.enlarge_panel
-#print axioms ChargeCalibration.enlarge_experiment
-#print axioms ChargeCalibration.weight_mono
```

### `research/ChargeCalibration/Contact.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Contact.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Contact.lean
+++ b/src179/research/ChargeCalibration/Contact.lean
@@ -55,5 +55,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.contrast_eq
-#print axioms ChargeCalibration.literal_identity
-#print axioms ChargeCalibration.contact_identity
```

### `research/ChargeCalibration/Stress.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stress.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stress.lean
+++ b/src179/research/ChargeCalibration/Stress.lean
@@ -47,6 +47,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.realFrame_sum
-#print axioms ChargeCalibration.realFrame_axis
-#print axioms ChargeCalibration.stress_real
-#print axioms ChargeCalibration.stress_values
```

### `research/ChargeCalibration/Tilt.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Tilt.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Tilt.lean
+++ b/src179/research/ChargeCalibration/Tilt.lean
@@ -39,5 +39,5 @@
   exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F := tilt s G) (F' := fun b x => (s x : ℂ) * tilt s G b x)
-    (bound := fun x => K * Real.exp ((‖β‖ + 1) * K) * ‖G x‖) one_pos
+    (bound := fun x => K * Real.exp ((‖β‖ + 1) * K) * ‖G x‖) (Metric.ball_mem_nhds β one_pos)
     (Eventually.of_forall fun b => (hi b).aestronglyMeasurable) (hi β)
     ((Complex.measurable_ofReal.comp hs).aestronglyMeasurable.mul (hi β).aestronglyMeasurable)
@@ -47,5 +47,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.tilt_derivative
-#print axioms ChargeCalibration.tilt_bound
-#print axioms ChargeCalibration.differentiate_tilt
```

### `research/ChargeCalibration/Plaquettes.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Plaquettes.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Plaquettes.lean
+++ b/src179/research/ChargeCalibration/Plaquettes.lean
@@ -41,6 +41,6 @@
     (density p β : ℂ) = Complex.exp (β * (action p : ℂ)) * (density p 0 : ℂ) := by
   have h := prod_weight (β : ℂ) p
-  simpa [weight_real, density, show ∀ u, plaquetteWeight 0 u = collar u from
-    fun u => by simp [plaquetteWeight]] using h
+  simpa [weight_real, density, apply_ite Complex.ofReal,
+    show ∀ u, plaquetteWeight 0 u = collar u from fun u => by simp [plaquetteWeight]] using h
 
 theorem continuous_action (p : Config n → Squares n)
@@ -48,6 +48,6 @@
     Continuous fun U => action (p U) := by
   unfold action
-  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ =>
-    continuous_finset_sum _ fun ν _ => ?_
+  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
+    continuous_finsetSum _ fun ν _ => ?_
   split_ifs
   · exact (traceReal_continuous.comp (hp x μ ν)).div_const 2
@@ -56,6 +56,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.square_count
-#print axioms ChargeCalibration.bare_eq
-#print axioms ChargeCalibration.density_exp
-#print axioms ChargeCalibration.continuous_action
```

### `research/ChargeCalibration/Insertion.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Insertion.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Insertion.lean
+++ b/src179/research/ChargeCalibration/Insertion.lean
@@ -48,4 +48,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.extract_count
-#print axioms ChargeCalibration.insertion_formula
```

### `research/ChargeCalibration/Ensembles.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Ensembles.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Ensembles.lean
+++ b/src179/research/ChargeCalibration/Ensembles.lean
@@ -56,5 +56,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.plain_derivative
-#print axioms ChargeCalibration.twisted_derivative
-#print axioms ChargeCalibration.ratio_derivative
```

### `research/ChargeCalibration/LatticeEnergy.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeEnergy.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeEnergy.lean
+++ b/src179/research/ChargeCalibration/LatticeEnergy.lean
@@ -36,5 +36,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.positive_plain
-#print axioms ChargeCalibration.finite_energy
-#print axioms ChargeCalibration.energy_from_sample
```

### `research/ChargeCalibration/Speed.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Speed.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Speed.lean
+++ b/src179/research/ChargeCalibration/Speed.lean
@@ -42,5 +42,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.on_disk
-#print axioms ChargeCalibration.speed_derivative
-#print axioms ChargeCalibration.speed_floor
```

### `research/ChargeCalibration/DivideSpeed.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/DivideSpeed.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/DivideSpeed.lean
+++ b/src179/research/ChargeCalibration/DivideSpeed.lean
@@ -32,4 +32,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.remove_speed
-#print axioms ChargeCalibration.trace_limit
```

### `research/ChargeCalibration/Deficit.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Deficit.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Deficit.lean
+++ b/src179/research/ChargeCalibration/Deficit.lean
@@ -48,7 +48,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.upper_exists
-#print axioms ChargeCalibration.deficit_floor
-#print axioms ChargeCalibration.physical_units
-#print axioms ChargeCalibration.shifted_nonneg
-#print axioms ChargeCalibration.recover_exponent
```

### `research/ChargeCalibration/ActionRows.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/ActionRows.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/ActionRows.lean
+++ b/src179/research/ChargeCalibration/ActionRows.lean
@@ -65,4 +65,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.cancel_scalar
-#print axioms ChargeCalibration.sample_limit
```

### `research/ChargeCalibration/Law.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Law.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Law.lean
+++ b/src179/research/ChargeCalibration/Law.lean
@@ -59,5 +59,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.one_good
-#print axioms ChargeCalibration.value_add
-#print axioms ChargeCalibration.value_smul
```

### `research/ChargeCalibration/BareWord.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/BareWord.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/BareWord.lean
+++ b/src179/research/ChargeCalibration/BareWord.lean
@@ -41,13 +41,6 @@
     value F β (∑ j, O j) = ∑ j, value F β (O j) := by
   simp only [value, Finset.sum_apply, map_sum, Finset.mul_sum]
-  rw [integral_finset_sum _ (fun j _ => F.integrable β (O j) (hO j)), Complex.re_sum]
+  rw [integral_finsetSum _ (fun j _ => F.integrable β (O j) (hO j)), Complex.re_sum]
 
 end ChargeCalibration
 
-#print axioms ChargeCalibration.bare_good
-#print axioms ChargeCalibration.empty_A
-#print axioms ChargeCalibration.empty_P
-#print axioms ChargeCalibration.bare_value
-#print axioms ChargeCalibration.bare_A
-#print axioms ChargeCalibration.bare_P
-#print axioms ChargeCalibration.value_sum
```

### `research/ChargeCalibration/Stencil.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stencil.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stencil.lean
+++ b/src179/research/ChargeCalibration/Stencil.lean
@@ -57,7 +57,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.stress_good
-#print axioms ChargeCalibration.main_good
-#print axioms ChargeCalibration.residual_good
-#print axioms ChargeCalibration.split_word
-#print axioms ChargeCalibration.read_diagonal
```

### `research/ChargeCalibration/Measurements.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Measurements.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Measurements.lean
+++ b/src179/research/ChargeCalibration/Measurements.lean
@@ -44,4 +44,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.divide_word
-#print axioms ChargeCalibration.measure_both
```

### `research/ChargeCalibration/LatticeTrace.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeTrace.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/LatticeTrace.lean
+++ b/src179/research/ChargeCalibration/LatticeTrace.lean
@@ -39,4 +39,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.diagonal_sum
-#print axioms ChargeCalibration.trace_of_lattice
```

### `research/ChargeCalibration/Realization.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Realization.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Realization.lean
+++ b/src179/research/ChargeCalibration/Realization.lean
@@ -20,5 +20,4 @@
   generalize -m/a = u
   field_simp
-  ring
 
 /-- Derive the identity at the level of the actual bare log derivative.
@@ -37,4 +36,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.cancel_units
-#print axioms ChargeCalibration.energy_eq
```

### `research/ChargeCalibration/Source.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Source.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Source.lean
+++ b/src179/research/ChargeCalibration/Source.lean
@@ -40,5 +40,5 @@
   obtain ⟨q₀,hq⟩ := cutoff_exists d
   exact ⟨k, d, q₀, hs, hq,
-    (mul_le_mul_of_nonneg_right (add_le_add_right hν 1) (volume_nonneg n₀ k)).trans hk⟩
+    (mul_le_mul_of_nonneg_right (add_le_add_left hν 1) (volume_nonneg n₀ k)).trans hk⟩
 
 theorem shift_experiment {i k : ℕ} {d : Cell} {H a m : ℝ}
@@ -52,5 +52,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.volume_nonneg
-#print axioms ChargeCalibration.choose_cell
-#print axioms ChargeCalibration.shift_experiment
```

### `research/ChargeCalibration/Growth.lean`

Origin: `origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Growth.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Growth.lean
+++ b/src179/research/ChargeCalibration/Growth.lean
@@ -49,6 +49,2 @@
 end ChargeCalibration
 
-#print axioms ChargeCalibration.constant_nonneg
-#print axioms ChargeCalibration.one_box
-#print axioms ChargeCalibration.growth_of_upper
-#print axioms ChargeCalibration.energyGrowth
```

### `research/XuGap/ActualFiniteBerezinU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteBerezinU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteBerezinU01.lean
+++ b/src179/research/XuGap/ActualFiniteBerezinU01.lean
@@ -90,9 +90,4 @@
         (n*(n*n))*i.1.1.val) := rfl
 
-#print axioms valid_pair_indices
-#print axioms ordered_slot_lex
-#print axioms ordered_eq_expanded
-#print axioms top_repeat_zero
-#print axioms ordered_odd_zero
 end
 end XuGap.ActualFiniteBerezinU01
```

### `research/XuGap/ActualFiniteSU2OverlapU01.lean`

Origin: `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualFiniteSU2OverlapU01.lean`

```diff
--- a/origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualFiniteSU2OverlapU01.lean
+++ b/src179/research/XuGap/ActualFiniteSU2OverlapU01.lean
@@ -258,13 +258,4 @@
   rw [FixedRegulator.originalExpectation,fixed_source_vacuum,div_self h]
 
-#print axioms fixed_massless_literal
-#print axioms fixed_source_vacuum
-#print axioms fixed_source_same_denominator
-#print axioms fixed_empty_expectation
-#print axioms massive_zero
-#print axioms slotCount_eq
-#print axioms fieldWord_empty
-#print axioms numerator_empty
-#print axioms expectation_empty
 end
 end XuGap.ActualFiniteSU2OverlapU01
```

### `research/XuGap/ActualMicroscopicRowsU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualMicroscopicRowsU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualMicroscopicRowsU01.lean
+++ b/src179/research/XuGap/ActualMicroscopicRowsU01.lean
@@ -117,14 +117,4 @@
   simp [mul_assoc]
 
-#print axioms chargeSpin_literal
-#print axioms adjColor_physical
-#print axioms retreat_advance
-#print axioms advance_comm
-#print axioms first_leaf_plaquette
-#print axioms supercurrent_offsite
-#print axioms trace_offsite
-#print axioms seam_at_cut
-#print axioms seam_off_cut
-#print axioms fixed_clover_pair_same_denominator
 end
 end XuGap.ActualMicroscopicRowsU01
```

### `research/XuGap/ActualSU2HaarU01.lean`

Origin: `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualSU2HaarU01.lean`

```diff
--- a/origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualSU2HaarU01.lean
+++ b/src179/research/XuGap/ActualSU2HaarU01.lean
@@ -91,13 +91,4 @@
   rw [measure_univ,one_smul]
   rfl
-#print axioms mat_mem_special
-#print axioms mat_surjective_special
-#print axioms mat_injective
-#print axioms haar_unique
-#print axioms unitary_closed
-#print axioms unitary_entry_norm
-#print axioms unitary_compact
-#print axioms su_closed
-#print axioms haar_univ
 end
 end XuGap.ActualSU2HaarU01
```

### `research/XuGap/ActualU1AdjointAlgebraU01.lean`

Origin: `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1AdjointAlgebraU01.lean`

```diff
--- a/origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1AdjointAlgebraU01.lean
+++ b/src179/research/XuGap/ActualU1AdjointAlgebraU01.lean
@@ -164,23 +164,6 @@
     Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> nlinarith
 
-#print axioms adjoint_trace_real
-#print axioms skew_traceless_expand
-#print axioms adjoint_expand
-#print axioms adjoint_mul
-#print axioms adjoint_inverse
-#print axioms adjoint_unitaryL
-#print axioms adjoint_unitaryR
 end
 end XuGap.ActualU1AdjointAlgebraU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1AdjointAlgebraU01.adjColor_eq_colorCoeff
-#print axioms XuGap.ActualU1AdjointAlgebraU01.adjoint_one
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorBasis_skew
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorBasis_trace
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_add
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_basis
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_formula
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_smul
-#print axioms XuGap.ActualU1AdjointAlgebraU01.colorCoeff_sum
-#print axioms XuGap.ActualU1AdjointAlgebraU01.fund_one
```

### `research/XuGap/ActualU1AdjointChordU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointChordU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointChordU01.lean
+++ b/src179/research/XuGap/ActualU1AdjointChordU01.lean
@@ -4,5 +4,5 @@
 namespace XuGap.ActualU1AdjointChordU01
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm
+open scoped Matrix Matrix.Norms.L2Operator
 open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
 open ActualU1MatrixSpectralU01
@@ -38,6 +38,4 @@
   have ha := actual_plaquette_admitted β U h x μ ν hμν
   linarith
-#print axioms adjoint_chord_le
-#print axioms actual_adjoint_plaquette_admitted
 end
 end XuGap.ActualU1AdjointChordU01
```

### `research/XuGap/ActualU1AdmittedPolarityU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdmittedPolarityU01.lean
+++ b/src179/research/XuGap/ActualU1AdmittedPolarityU01.lean
@@ -4,5 +4,5 @@
 namespace XuGap.ActualU1AdmittedPolarityU01
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm
+open scoped Matrix Matrix.Norms.L2Operator
 open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
 open ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
@@ -62,9 +62,4 @@
       Summable (fun k:ℕ => (signCoeff k:ℂ) • (slack (wilsonH U))^k) :=
   polarity_series_summable _ (actual_slack_admitted β U h)
-#print axioms shift_commutator_admitted
-#print axioms actual_wilson_hermitian
-#print axioms actual_slack_admitted
-#print axioms actual_wilson_gap
-#print axioms actual_series_summable
 end
 end XuGap.ActualU1AdmittedPolarityU01
```

### `research/XuGap/ActualU1BlockShiftU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1BlockShiftU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1BlockShiftU01.lean
+++ b/src179/research/XuGap/ActualU1BlockShiftU01.lean
@@ -7,5 +7,5 @@
 namespace XuGap.ActualU1BlockShiftU01
 noncomputable section
-open scoped Matrix BigOperators Matrix.L2OpNorm
+open scoped Matrix BigOperators Matrix.Norms.L2Operator
 open Complex Finset
 variable {P F : Type*} [Fintype P] [DecidableEq P] [Fintype F] [DecidableEq F]
@@ -26,5 +26,5 @@
   rw [Finset.sum_eq_single (π x)]
   · by_cases hy : y=τ (π x)
-    · simp [hy,Matrix.mul_apply]
+    · simp [hy]
     · simp [hy]
   · intro z hz hne
@@ -111,14 +111,6 @@
   exact hy2
 
-#print axioms blockShift_norm_le
-#print axioms blockShift_mul
-#print axioms blockShift_star
-#print axioms blockShift_unitaryL
-#print axioms blockShift_unitaryR
-#print axioms blockShift_mulVec
 end
 end XuGap.ActualU1BlockShiftU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1BlockShiftU01.blockShift_one
-#print axioms XuGap.ActualU1BlockShiftU01.blockShift_sub
```

### `research/XuGap/ActualU1FiniteInput.lean`

Origin: `origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean
+++ b/src179/research/XuGap/ActualU1FiniteInput.lean
@@ -98,10 +98,4 @@
       (stages j).originalExpectation q.degree q.rows := rfl
 
-#print axioms actualU1_finite_source_literal
-#print axioms actualU1_denominator_expanded
-#print axioms actualU1_numerator_expanded
-#print axioms actualU1_source_quotient_expanded
-#print axioms actualU1_empty_word_original_vacuum
-#print axioms actualU1_cutoff_source_literal
 end
 end XuGap
```

### `research/XuGap/ActualU1FiniteWellDefined.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean
+++ b/src179/research/XuGap/ActualU1FiniteWellDefined.lean
@@ -6,5 +6,5 @@
 noncomputable section
 open MeasureTheory
-open scoped Matrix Matrix.L2OpNorm
+open scoped Matrix Matrix.Norms.L2Operator
 open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01 
 open ActualU1SourceWellDefinedU01 ActualU1GaugeContinuityU01 ActualMicroscopicRowsU01
@@ -73,6 +73,6 @@
     Continuous (fun U:Config n=>clover U x ρ σ) := by
   unfold clover
-  apply continuous_const.smul
-  apply continuous_finset_sum
+  refine Continuous.const_smul ?_ (1/8:ℂ)
+  apply continuous_finsetSum
   intro p _
   exact (actual_holonomy_continuous x _).sub (actual_holonomy_continuous x _).matrix_conjTranspose
@@ -81,10 +81,10 @@
     Continuous (fun U:Config n=>curvatureSpin U x a) := by
   unfold curvatureSpin curvatureCoord
-  apply continuous_const.smul
-  apply continuous_finset_sum
+  refine Continuous.const_smul ?_ (1/2:ℂ)
+  apply continuous_finsetSum
   intro ρ _
-  apply continuous_finset_sum
+  apply continuous_finsetSum
   intro σ _
-  apply Continuous.smul _ continuous_const
+  refine Continuous.smul (f := fun a_1 : Config n => Complex.ofReal (-2 * traceReal (physicalGenerator a * clover a_1 x ρ σ))) ?_ continuous_const
   exact Complex.continuous_ofReal.comp (continuous_const.mul
     (traceReal_continuous.comp (continuous_const.mul (actual_clover_continuous x ρ σ))))
@@ -120,11 +120,11 @@
   unfold actualEquationExtension
   apply continuous_const.mul
-  apply continuous_finset_sum
+  apply continuous_finsetSum
   intro j _
   apply continuous_const.mul
   have hM : Continuous (fun U:r.gaugeConfig =>
       (((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))):Op r.geometry.n)) :=
-    continuous_const.smul (continuous_const.add (continuous_const.mul
-      (polarityExtension_continuous.comp wilsonH_continuous)))
+    (continuous_const.add (continuous_const.mul
+      (polarityExtension_continuous.comp wilsonH_continuous))).const_smul (1/2:ℂ)
   exact (continuous_apply i).comp ((continuous_apply j).comp hM)
 
@@ -150,21 +150,6 @@
     exact he j U hU
 
-#print axioms actualU1_numerator_integrable_of_row_representatives
-#print axioms actualU1_admitted_halfOverlap_spectral
-#print axioms actualU1_admitted_sign_series
-#print axioms actualU1_admitted_gap
-#print axioms actualU1_vacuum_integrable
-#print axioms actualU1_numerator_integrable
-#print axioms actualU1_numerator_integrable_on_support
-#print axioms actual_supercurrentRow_continuous
-#print axioms actual_curvatureTraceRow_continuous
-#print axioms actualEquationExtension_continuous
-#print axioms actualEquationExtension_eq
 end
 end XuGap
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.actual_clover_continuous
-#print axioms XuGap.actual_curvatureSpin_continuous
-#print axioms XuGap.actual_edge_continuous
-#print axioms XuGap.actual_holonomy_continuous
```

### `research/XuGap/ActualU1GaugeAdmissionU01.lean`

Origin: `origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1GaugeAdmissionU01.lean`

```diff
--- a/origin/main:n1/research/target_many_fields_20261231/research/XuGap/ActualU1GaugeAdmissionU01.lean
+++ b/src179/research/XuGap/ActualU1GaugeAdmissionU01.lean
@@ -142,23 +142,6 @@
   exact collar_chord_lt _ hc
 
-#print axioms actual_plaquette_admitted
-#print axioms collar_chord_lt
-#print axioms fund_unitaryL
-#print axioms fund_det
-#print axioms fundamental_form
-#print axioms fundamental_trace_real
-#print axioms fundamental_chord_sq
 end
 end XuGap.ActualU1GaugeAdmissionU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1GaugeAdmissionU01.bump_chord_lt
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_inv
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_mul
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_norm_one
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_star_adjugate
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fund_unitaryR
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_add_star
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_chord_matrix
-#print axioms XuGap.ActualU1GaugeAdmissionU01.fundamental_trace_le
-#print axioms XuGap.ActualU1GaugeAdmissionU01.plaquette_group_matrix
```

### `research/XuGap/ActualU1GaugeContinuityU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeContinuityU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeContinuityU01.lean
+++ b/src179/research/XuGap/ActualU1GaugeContinuityU01.lean
@@ -27,6 +27,10 @@
     exact cutoffBump_continuous.comp
       (continuous_fst.matrix_conjTranspose.mul (fundamental_continuous.comp continuous_snd))
-  letI : LocallyCompactSpace Mat2 := by unfold Mat2 Matrix; infer_instance
-  simpa [collar] using continuous_parametric_integral_of_continuous (μ:=gaugeHaar) hf isCompact_univ
+  letI : LocallyCompactSpace Mat2 := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
+  have hc := continuous_parametric_integral_of_continuous (μ:=gaugeHaar) hf isCompact_univ
+  have hc' : Continuous (fun x : Mat2 => ∫ y : SU2, cutoffBump (fundamental y) * cutoffBump (star x * fundamental y) ∂gaugeHaar) := by
+    simpa only [MeasureTheory.Measure.restrict_univ] using hc
+  unfold collar
+  convert hc' using 1
 theorem plaquette_continuous {n:ℕ} [NeZero n] (x:Site n) (μ ν:Fin 4) :
     Continuous (fun U:Config n=>plaquette U x μ ν) := by
@@ -38,9 +42,9 @@
     Continuous (gaugeDensity (n:=n) β) := by
   unfold gaugeDensity
-  apply continuous_finset_prod
+  apply continuous_finsetProd
   intro x _
-  apply continuous_finset_prod
+  apply continuous_finsetProd
   intro μ _
-  apply continuous_finset_prod
+  apply continuous_finsetProd
   intro ν _
   by_cases h:μ<ν
@@ -51,10 +55,4 @@
   · simp only [if_neg h]
     exact continuous_const
-#print axioms fundamental_continuous
-#print axioms traceReal_continuous
-#print axioms cutoffBump_continuous
-#print axioms collar_continuous
-#print axioms plaquette_continuous
-#print axioms gaugeDensity_continuous
 end
 end XuGap.ActualU1GaugeContinuityU01
```

### `research/XuGap/ActualU1MatrixSpectralU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1MatrixSpectralU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1MatrixSpectralU01.lean
+++ b/src179/research/XuGap/ActualU1MatrixSpectralU01.lean
@@ -1,3 +1,5 @@
 import Mathlib.Analysis.CStarAlgebra.Matrix
+import Mathlib.Analysis.Matrix.Spectrum
+import Mathlib.Analysis.Matrix.PosDef
 import Mathlib.LinearAlgebra.Matrix.PosDef
 import Mathlib.Tactic.Linarith
@@ -8,5 +10,5 @@
 namespace XuGap.ActualU1MatrixSpectralU01
 noncomputable section
-open scoped Matrix BigOperators Matrix.L2OpNorm InnerProductSpace ComplexOrder
+open scoped Matrix BigOperators Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
 open Complex Finset
 variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
@@ -29,6 +31,6 @@
   apply Finset.sum_le_sum
   intro i hi
-  change ‖(Matrix.toEuclideanLin (Matrix.diagonal d) x) i‖^2≤r^2*‖x i‖^2
-  rw [Matrix.toEuclideanLin_apply]
+  change ‖(Matrix.toLpLin 2 2 (Matrix.diagonal d) x) i‖^2≤r^2*‖x i‖^2
+  rw [Matrix.toLpLin_apply]
   change ‖(Matrix.diagonal d *ᵥ (fun j => x j)) i‖^2≤_
   rw [Matrix.mulVec_diagonal,norm_mul,mul_pow]
@@ -56,13 +58,13 @@
   change (Matrix.trace (U*Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*star U)).re=_
   rw [Matrix.trace_mul_comm,←mul_assoc,show star U*U=1 from hA.eigenvectorUnitary.property.1,one_mul]
-  simp [Matrix.trace,Matrix.diag,Matrix.diagonal_apply,RCLike.ofReal_re]
+  simp [Matrix.trace,Matrix.diag]
 
 theorem posSemidef_norm_le_trace (A : Op I) (hA : A.PosSemidef) : ‖A‖≤(Matrix.trace A).re := by
   rw [trace_eigenvalues A hA.1]
   apply hermitian_norm_le A hA.1
-  · exact Finset.sum_nonneg (fun i _ => hA.eigenvalues_nonneg i)
+  · exact Finset.sum_nonneg (fun i _ => Matrix.PosSemidef.eigenvalues_nonneg hA i)
   · intro i
-    rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
-    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
+    rw [abs_of_nonneg (Matrix.PosSemidef.eigenvalues_nonneg hA i)]
+    exact Finset.single_le_sum (fun j _ => Matrix.PosSemidef.eigenvalues_nonneg hA j) (Finset.mem_univ i)
 
 theorem norm_sq_le_trace_star_mul (A : Op I) : ‖A‖^2≤(Matrix.trace (star A*A)).re := by
@@ -72,12 +74,6 @@
   exact posSemidef_norm_le_trace (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A)
 
-#print axioms diagonal_norm_le
-#print axioms hermitian_norm_le
-#print axioms trace_eigenvalues
-#print axioms norm_sq_le_trace_star_mul
 end
 end XuGap.ActualU1MatrixSpectralU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1MatrixSpectralU01.posSemidef_norm_le_trace
-#print axioms XuGap.ActualU1MatrixSpectralU01.unitary_norm
```

### `research/XuGap/ActualU1PolarityConvergenceU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolarityConvergenceU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolarityConvergenceU01.lean
+++ b/src179/research/XuGap/ActualU1PolarityConvergenceU01.lean
@@ -7,5 +7,5 @@
 namespace XuGap.ActualU1PolarityConvergenceU01
 noncomputable section
-open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
+open scoped Matrix BigOperators Matrix.Norms.L2Operator ComplexOrder
 open ActualU1MatrixSpectralU01
 variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
@@ -15,5 +15,5 @@
     |hA.eigenvalues i|≤‖A‖ := by
   have h := Matrix.l2_opNorm_mulVec A (hA.eigenvectorBasis i)
-  change ‖(EuclideanSpace.equiv I ℂ).symm (A *ᵥ ((WithLp.equiv 2 (I → ℂ)) (hA.eigenvectorBasis i)))‖≤_ at h
+  change ‖(EuclideanSpace.equiv I ℂ).symm (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖≤_ at h
   rw [hA.mulVec_eigenvectorBasis] at h
   change ‖(hA.eigenvalues i:ℝ) • hA.eigenvectorBasis i‖≤
@@ -42,7 +42,7 @@
     by_cases hij : i=j
     · subst j
-      simp [d,Matrix.one_apply]
+      simp [d]
       ring
-    · simp [d,Matrix.one_apply,hij]
+    · simp [d,hij]
   have hEq : (1:Mat I)-(1/256:ℂ) • (1+P)=U*Matrix.diagonal d*star U := by
     rw [hdm]
@@ -82,7 +82,6 @@
     change H*ᵥ (H*ᵥ ⇑(hH.eigenvectorBasis i))=_
     rw [hHv,Matrix.mulVec_smul,hHv,smul_smul,pow_two]
-    rfl
   have hb := Matrix.l2_opNorm_mulVec ((1:Mat I)-(1/256:ℂ) • H^2) v
-  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,hHv2] at hb
+  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hHv2] at hb
   have hvec : (fun j => v j) - (1/256:ℂ) • ((hH.eigenvalues i)^2 • (fun j => v j)) =
       ((1-(hH.eigenvalues i)^2/256:ℝ):ℂ) • (fun j => v j) := by
@@ -120,13 +119,6 @@
   exact (mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans (norm_pow_le _ _)
 
-#print axioms psd_slack_norm
-#print axioms slack_norm_from_gram
-#print axioms hermitian_gap_from_slack
-#print axioms signCoeff_nonneg
-#print axioms signCoeff_le_one
-#print axioms polarity_series_summable
 end
 end XuGap.ActualU1PolarityConvergenceU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1PolarityConvergenceU01.eigen_abs_le_norm
```

### `research/XuGap/ActualU1PolaritySpectralU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean
+++ b/src179/research/XuGap/ActualU1PolaritySpectralU01.lean
@@ -7,5 +7,5 @@
 namespace XuGap.ActualU1PolaritySpectralU01
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01
 open ActualU1PolarityConvergenceU01 ActualU1SignScalarU01
@@ -152,17 +152,6 @@
     abs_nonneg ((actual_wilson_hermitian U).eigenvalues i),norm_nonneg (wilsonH U)]
 
-#print axioms scalar_sign_eval
-#print axioms spec_summation
-#print axioms spectral_series_identity
-#print axioms actual_wilson_norm_bound
-#print axioms actual_polarity_is_spectral_sign
 end
 end XuGap.ActualU1PolaritySpectralU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_add
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_mul
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_one
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_pow
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_smul
-#print axioms XuGap.ActualU1PolaritySpectralU01.spec_sub
```

### `research/XuGap/ActualU1SignScalarU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SignScalarU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SignScalarU01.lean
+++ b/src179/research/XuGap/ActualU1SignScalarU01.lean
@@ -12,5 +12,5 @@
 
 lemma c_step (n : ℕ) : (n+1:ℝ)*signCoeff (n+1)=(n+1/2:ℝ)*signCoeff n := by
-  rw [signCoeff]; field_simp; ring
+  rw [signCoeff]; field_simp
 lemma c_nn (n : ℕ) : 0 ≤ signCoeff n := by
   induction n with
@@ -66,13 +66,5 @@
       rw [← mem_antidiagonal.mp hp, pow_add]; ring
     _ = _ := tsum_geometric_of_lt_one hr hr'
-#print axioms c_conv
-#print axioms bin_sq
 end XuGap.ActualU1SignScalarU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1SignScalarU01.bin_nonneg
-#print axioms XuGap.ActualU1SignScalarU01.bin_summable
-#print axioms XuGap.ActualU1SignScalarU01.c_le
-#print axioms XuGap.ActualU1SignScalarU01.c_nn
-#print axioms XuGap.ActualU1SignScalarU01.c_norm
-#print axioms XuGap.ActualU1SignScalarU01.c_step
```

### `research/XuGap/ActualU1SourceWellDefinedU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SourceWellDefinedU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SourceWellDefinedU01.lean
+++ b/src179/research/XuGap/ActualU1SourceWellDefinedU01.lean
@@ -1,10 +1,10 @@
 import XuGap.ActualU1PolarityConvergenceU01
 import XuGap.ActualU1GaugeContinuityU01
-import Mathlib.Analysis.NormedSpace.FunctionSeries
+import Mathlib.Analysis.Normed.Group.FunctionSeries
 import Mathlib.Tactic.FunProp
 set_option linter.unusedVariables false
 namespace XuGap.ActualU1SourceWellDefinedU01
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open MeasureTheory
 open ActualFiniteSU2OverlapU01 ActualU1GaugeContinuityU01
@@ -30,10 +30,10 @@
   apply continuous_const.mul
   apply continuous_const.add
-  apply continuous_finset_sum
+  apply continuous_finsetSum
   intro μ _
-  exact (continuous_const.sub (continuous_const.smul
-      ((shift_continuous μ).add (shift_continuous μ).matrix_conjTranspose))).add
-    (continuous_const.mul (continuous_const.smul
-      ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose)))
+  exact (continuous_const.sub (((shift_continuous (n := n) μ).add
+      (shift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ))).add
+    (continuous_const.mul (((shift_continuous (n := n) μ).sub
+      (shift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)))
 
 /-- Proof-only continuous extension. It changes no weighted integrand on the actual
@@ -47,9 +47,10 @@
     fun_prop
   unfold clippedSlack
-  apply Continuous.smul _ hs
-  apply Complex.continuous_ofReal.comp
-  apply continuous_const.div (continuous_const.max hs.norm)
-  intro H
-  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
+  have hf : Continuous fun H : ActualFiniteSU2OverlapU01.Op n =>
+      Complex.ofReal ((1023/1024:ℝ) / max (1023/1024:ℝ) ‖slack H‖) :=
+    Complex.continuous_ofReal.comp
+      (continuous_const.div (continuous_const.max hs.norm)
+        (fun H => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))
+  exact hf.smul hs
 
 theorem clippedSlack_norm {n:ℕ} (H:ActualFiniteSU2OverlapU01.Op n) :
@@ -69,13 +70,15 @@
 theorem polarityExtension_continuous {n:ℕ} [NeZero n] : Continuous (polarityExtension (n:=n)) := by
   unfold polarityExtension
-  apply (continuous_const.smul continuous_id).mul
-  apply continuous_tsum (u:=fun k:ℕ => (1023/1024:ℝ)^k)
-  · intro k
-    exact continuous_const.smul (clippedSlack_continuous.pow k)
-  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
-  · intro k H
-    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
-    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans
-      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (clippedSlack_norm H) _)
+  have hts : Continuous fun H : ActualFiniteSU2OverlapU01.Op n =>
+      ∑' k : ℕ, (signCoeff k:ℂ) • (clippedSlack H)^k := by
+    apply continuous_tsum (u:=fun k:ℕ => (1023/1024:ℝ)^k)
+    · intro k
+      exact ((clippedSlack_continuous (n := n)).pow k).const_smul (signCoeff k : ℂ)
+    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
+    · intro k H
+      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
+      exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans
+        (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (clippedSlack_norm H) _)
+  exact (continuous_id.const_smul (1/16:ℂ)).mul hts
 
 theorem polarityExtension_eq_actual {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
@@ -91,7 +94,8 @@
     Continuous (fun U:Config n=>majoranaExtension U m) := by
   unfold majoranaExtension
-  exact continuous_const.mul (continuous_const.add (continuous_const.smul
-    (continuous_const.smul (continuous_const.add (continuous_const.mul
-      (polarityExtension_continuous.comp wilsonH_continuous))))))
+  exact continuous_const.mul (continuous_const.add
+    (((continuous_const.add (continuous_const.mul
+      (polarityExtension_continuous.comp wilsonH_continuous))).const_smul (1/2:ℂ)).const_smul
+      ((1-m:ℝ):ℂ)))
 theorem majoranaExtension_eq_actual {n:ℕ} [NeZero n] (β m:ℝ) (U:Config n)
     (h:‖slack (wilsonH U)‖≤1023/1024) : majoranaExtension U m=majoranaMatrix U m := by
@@ -107,12 +111,12 @@
   · split
     · apply Continuous.div_const
-      apply continuous_finset_sum
+      apply continuous_finsetSum
       intro π _
       apply Continuous.mul
       · apply continuous_const.mul
-        apply continuous_finset_prod
+        apply continuous_finsetProd
         intro j _
         exact (continuous_apply _).comp ((continuous_apply _).comp hf)
-      · apply continuous_finset_prod
+      · apply continuous_finsetProd
         intro j _
         exact (continuous_apply _).comp ((continuous_apply _).comp hA)
@@ -165,20 +169,6 @@
   rw [he]
   exact actual_weighted_word_integrable β m k f' hf' hSupport
-#print axioms actual_weighted_word_integrable_on_support
-#print axioms wilsonH_continuous
-#print axioms clippedSlack_norm
-#print axioms clippedSlack_eq
-#print axioms polarityExtension_eq_actual
-#print axioms polarityExtension_continuous
-#print axioms majoranaExtension_eq_actual
-#print axioms actual_weighted_word_continuous
-#print axioms actual_weighted_word_integrable
 end
 end XuGap.ActualU1SourceWellDefinedU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1SourceWellDefinedU01.adjColor_continuous
-#print axioms XuGap.ActualU1SourceWellDefinedU01.clippedSlack_continuous
-#print axioms XuGap.ActualU1SourceWellDefinedU01.majoranaExtension_continuous
-#print axioms XuGap.ActualU1SourceWellDefinedU01.orderedWord_continuous
-#print axioms XuGap.ActualU1SourceWellDefinedU01.shift_continuous
```

### `research/XuGap/ActualU1WilsonFrameU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonFrameU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonFrameU01.lean
+++ b/src179/research/XuGap/ActualU1WilsonFrameU01.lean
@@ -3,5 +3,5 @@
 import XuGap.ActualU1WilsonGapAlgebraU01
 import XuGap.ActualMicroscopicRowsU01
-import Mathlib.Data.Matrix.Kronecker
+import Mathlib.LinearAlgebra.Matrix.Kronecker
 import Mathlib.Tactic.FinCases
 import Mathlib.Tactic.NoncommRing
@@ -11,5 +11,5 @@
 namespace XuGap.ActualU1WilsonFrameU01
 noncomputable section
-open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
+open scoped Matrix Kronecker BigOperators Matrix.Norms.L2Operator
 open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
 open ActualU1BlockShiftU01 ActualU1WilsonGapAlgebraU01 ActualMicroscopicRowsU01
@@ -193,40 +193,6 @@
     (actualWilsonFrame U).H=wilsonH U := rfl
 
-#print axioms actual_shift_unitaryL
-#print axioms actual_shift_unitaryR
-#print axioms liftSpin_shift_commute
-#print axioms actual_H_literal
-#print axioms gamma_cliff
-#print axioms grading_gamma
-#print axioms fiberColor_norm_le
 end
 end XuGap.ActualU1WilsonFrameU01
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1WilsonFrameU01.advancePerm_comm
-#print axioms XuGap.ActualU1WilsonFrameU01.advance_coord_other
-#print axioms XuGap.ActualU1WilsonFrameU01.advance_retreat
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_block
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_mul
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_one
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_star
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberColor_sub
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_mul
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_neg
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_one
-#print axioms XuGap.ActualU1WilsonFrameU01.fiberSpin_star
-#print axioms XuGap.ActualU1WilsonFrameU01.fiber_spin_color_commute
-#print axioms XuGap.ActualU1WilsonFrameU01.gamma_sq
-#print axioms XuGap.ActualU1WilsonFrameU01.gamma_star
-#print axioms XuGap.ActualU1WilsonFrameU01.grading_sq
-#print axioms XuGap.ActualU1WilsonFrameU01.grading_star
-#print axioms XuGap.ActualU1WilsonFrameU01.kronecker_star
-#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_block
-#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_mul
-#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_neg
-#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_one
-#print axioms XuGap.ActualU1WilsonFrameU01.liftSpin_star
-#print axioms XuGap.ActualU1WilsonFrameU01.seam_other
-#print axioms XuGap.ActualU1WilsonFrameU01.shiftFiber_unitaryL
-#print axioms XuGap.ActualU1WilsonFrameU01.shiftFiber_unitaryR
-#print axioms XuGap.ActualU1WilsonFrameU01.shift_block
```

### `research/XuGap/ActualU1WilsonGapAlgebraU01.lean`

Origin: `origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonGapAlgebraU01.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1WilsonGapAlgebraU01.lean
+++ b/src179/research/XuGap/ActualU1WilsonGapAlgebraU01.lean
@@ -10,5 +10,5 @@
 namespace XuGap.ActualU1WilsonGapAlgebraU01
 noncomputable section
-open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
+open scoped Matrix BigOperators Matrix.Norms.L2Operator ComplexOrder
 open ActualU1MatrixSpectralU01
 variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
@@ -291,10 +291,4 @@
   exact hb.trans (by ring_nf; exact le_rfl)
 
-#print axioms H_star
-#print axioms cross_error
-#print axioms crossGram_psd
-#print axioms gramSum_psd
-#print axioms gramSum_norm
-#print axioms H_square_error
 end WilsonFrame
 end
@@ -302,34 +296,2 @@
 
 -- Explicit audit-only public helper reports; original proof bodies unchanged.
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.add_left
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.fromCommute
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.neg_left
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.smul_left
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.star_left
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.sub_left
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.Switch.symm
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.H_square
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.H_square_cross
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_diff
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_lap
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.chir_star
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.crossGram_norm
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.diff_skew
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.diff_switch
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.gamma_norm
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.half_step
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_diff
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_diff_sq
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_factor
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_norm
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_pair_err
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_star
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.lap_switch
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.self_inc
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.shift_norm
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_diff
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_lap
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.spin_star
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_H0
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_inc
-#print axioms XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame.star_inc_mul_chir
```

### `research/XuGap/ActualU2APShiftPower.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2APShiftPower.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2APShiftPower.lean
+++ b/src179/research/XuGap/ActualU2APShiftPower.lean
@@ -6,13 +6,13 @@
 namespace XuGap.ActualU2APShiftPower
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass
 variable {n:ℕ} [NeZero n]
 
-def advanceN (x:Site n) (μ:Fin 4) (k:ℕ) : Site n :=
-  (if μ=0 then x.1+(k:Fin n) else x.1,
-   if μ=1 then x.2.1+(k:Fin n) else x.2.1,
-   if μ=2 then x.2.2.1+(k:Fin n) else x.2.2.1,
-   if μ=3 then x.2.2.2+(k:Fin n) else x.2.2.2)
+def advanceN {n:ℕ} [NeZero n] (x:Site n) (μ:Fin 4) (k:ℕ) : Site n :=
+  (if μ=0 then x.1+Fin.ofNat n k else x.1,
+   if μ=1 then x.2.1+Fin.ofNat n k else x.2.1,
+   if μ=2 then x.2.2.1+Fin.ofNat n k else x.2.2.1,
+   if μ=3 then x.2.2.2+Fin.ofNat n k else x.2.2.2)
 
 theorem advancePow (x:Site n) (μ:Fin 4) (k:ℕ) : ((advancePerm μ)^k) x=advanceN x μ k := by
@@ -21,5 +21,6 @@
   | succ k ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,ih]
-    fin_cases μ <;> simp [advancePerm,advance,advanceN,Nat.cast_succ,add_assoc]
+    fin_cases μ <;> simp [advancePerm,advance,advanceN,Fin.ofNat_eq_cast,add_assoc] <;>
+      apply Fin.ext <;> simp [Fin.val_add, Fin.val_natCast, Fin.val_one']
 
 theorem coord_advancePow (x:Site n) (μ:Fin 4) (k:ℕ) :
@@ -85,13 +86,4 @@
   by_cases h:i.1=j.1 <;> simp [blockShift,Matrix.one_apply,h,Prod.ext_iff,eq_comm]
 
-#print axioms advancePow
-#print axioms coord_advancePow
-#print axioms advancePow_n
-#print axioms apPhase_zero
-#print axioms apPhase_step
-#print axioms apPhase_n
-#print axioms identity_shift_block
-#print axioms identity_shift_pow
-#print axioms identity_shift_ap_power
 end
 end XuGap.ActualU2APShiftPower
```

### `research/XuGap/ActualU2AdmittedSkew.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2AdmittedSkew.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2AdmittedSkew.lean
+++ b/src179/research/XuGap/ActualU2AdmittedSkew.lean
@@ -1,9 +1,9 @@
 import XuGap.ActualU2SpinReality
 import XuGap.ActualU2PfaffianBinomial
-import Mathlib.Data.Matrix.Kronecker
+import Mathlib.LinearAlgebra.Matrix.Kronecker
 set_option linter.unusedSectionVars false
 namespace XuGap.ActualU2AdmittedSkew
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators Kronecker
+open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
 open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra ActualU2SpinReality
 open ActualU1AdmittedPolarityU01 ActualU2PfaffianBinomial
@@ -78,10 +78,4 @@
   rw [Matrix.transpose_mul,charge_transpose,mul_neg,actual_massive_charge_bilinear β U h]
 
-#print axioms binMatrix_commute_of
-#print axioms actual_slack_J_bilinear
-#print axioms actual_polarity_J_bilinear
-#print axioms actual_overlap_charge_bilinear
-#print axioms actual_massive_charge_bilinear
-#print axioms actual_majorana_skew
 end
 end XuGap.ActualU2AdmittedSkew
```

### `research/XuGap/ActualU2ChargeOrientation.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2ChargeOrientation.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2ChargeOrientation.lean
+++ b/src179/research/XuGap/ActualU2ChargeOrientation.lean
@@ -196,19 +196,4 @@
   vacuum_massive_positive_of_orientation β U h m hm hm1 (actual_reference_charge_positive g)
 
-#print axioms actual_pointwise_massless_nonnegative
-#print axioms actual_pointwise_massive_positive
-#print axioms pairCount_twice
-#print axioms chargePairPerm_block
-#print axioms chargePairPerm_even
-#print axioms pairWeight_positive
-#print axioms reindexed_charge_pair
-#print axioms ordered_charge_pair_reindex
-#print axioms ordered_pair_positive
-#print axioms actual_reference_charge_positive
-#print axioms localPairPerm_explicit
-#print axioms localPairPerm_even
-#print axioms localPairWeight_prod
-#print axioms chargeSpin_literal
-#print axioms localCharge_pair_matrix
 end
 end XuGap.ActualU2ChargeOrientation
```

### `research/XuGap/ActualU2DenominatorBridge.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2DenominatorBridge.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2DenominatorBridge.lean
+++ b/src179/research/XuGap/ActualU2DenominatorBridge.lean
@@ -60,6 +60,4 @@
   exact hI
 
-#print axioms actual_vacuum_weighted_continuous
-#print axioms denominator_positive_of_original_reference
 end
 end XuGap.ActualU2DenominatorBridge
```

### `research/XuGap/ActualU2EndpointBridge.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2EndpointBridge.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2EndpointBridge.lean
+++ b/src179/research/XuGap/ActualU2EndpointBridge.lean
@@ -4,5 +4,5 @@
 namespace XuGap.ActualU2EndpointBridge
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2ChargeOrientation
 open ActualU2DenominatorBridge ActualU2GaugeMass
@@ -70,7 +70,4 @@
   exact massless_vacuum_nonzero_of_overlap_unit g β (identityConfig g.n) (identity_gauge_positive β).ne' hflat
 
-#print axioms binMatrix_det_nonzero
-#print axioms massless_vacuum_nonzero_of_overlap_unit
-#print axioms original_massless_denominator_positive_of_flat_overlap_unit
 end
 end XuGap.ActualU2EndpointBridge
```

### `research/XuGap/ActualU2FlatInvertibility.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatInvertibility.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatInvertibility.lean
+++ b/src179/research/XuGap/ActualU2FlatInvertibility.lean
@@ -5,5 +5,5 @@
 namespace XuGap.ActualU2FlatInvertibility
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
+open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder
 open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01 ActualU1AdmittedPolarityU01
 open ActualU2GaugeMass ActualU2FlatKinetic ActualU2AdmittedSkew ActualU2PfaffianBinomial ActualU2GWAlgebra
@@ -82,9 +82,4 @@
   exact normal_unit_of_difference _ (actual_overlap_normal β U hg) hu
 
-#print axioms matrix_scalar_unit
-#print axioms binMatrix_selfadjoint
-#print axioms binMatrix_unit
-#print axioms normal_unit_of_difference
-#print axioms flat_overlap_unit
 end
 end XuGap.ActualU2FlatInvertibility
```

### `research/XuGap/ActualU2FlatKinetic.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatKinetic.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2FlatKinetic.lean
+++ b/src179/research/XuGap/ActualU2FlatKinetic.lean
@@ -1,5 +1,5 @@
 import XuGap.ActualU2APShiftPower
 import XuGap.ActualU2AdmittedSkew
-import Mathlib.Algebra.GeomSum
+import Mathlib.Algebra.Ring.GeomSum
 import Mathlib.Tactic.NoncommRing
 set_option linter.unusedSectionVars false
@@ -7,5 +7,5 @@
 namespace XuGap.ActualU2FlatKinetic
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
+open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder
 open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01 ActualU1BlockShiftU01
 open ActualU2GaugeMass ActualU2APShiftPower
@@ -14,5 +14,5 @@
 theorem matrix_isUnit_right_inv (A B:Op n) (h:A*B=1) : IsUnit A := by
   apply (Matrix.isUnit_iff_isUnit_det A).2
-  exact isUnit_of_mul_eq_one _ B.det (by rw [←Matrix.det_mul,h,Matrix.det_one])
+  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [←Matrix.det_mul,h,Matrix.det_one]⟩
 
 theorem flat_shift_commute (μ ν:Fin 4) : Commute (shift (identityConfig n) μ) (shift (identityConfig n) ν) := by
@@ -57,5 +57,5 @@
     have hd := congrArg Matrix.det hR
     rw [Matrix.det_mul,Matrix.det_one] at hd
-    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_eq_one_right _ _ hd)
+    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_exists_inv'.mpr ⟨R.det, hd⟩)
   have hT : IsUnit (star T) := matrix_isUnit_right_inv _ T (actual_shift_unitaryL _ μ)
   have hcoeff : IsUnit ((-1/2:ℂ) • (1:Op g.n)) := by
@@ -168,19 +168,4 @@
   abel
 
-#print axioms kinetic_square
-#print axioms kinetic_gram
-#print axioms kinetic_unit
-#print axioms WilsonEven_commute_kinetic
-#print axioms flat_X_parts
-#print axioms flat_X_normal
-#print axioms matrix_isUnit_right_inv
-#print axioms flat_shift_commute
-#print axioms flat_diff_commute
-#print axioms flat_lap_diff_commute
-#print axioms flat_diff_unit
-#print axioms kinetic_star
-#print axioms WilsonEven_star
-#print axioms kinetic_pair_cancel
-#print axioms kinetic_self_mul
 end
 end XuGap.ActualU2FlatKinetic
```

### `research/XuGap/ActualU2GWAlgebra.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GWAlgebra.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GWAlgebra.lean
+++ b/src179/research/XuGap/ActualU2GWAlgebra.lean
@@ -5,5 +5,5 @@
 namespace XuGap.ActualU2GWAlgebra
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm
+open scoped Matrix Matrix.Norms.L2Operator
 open ActualFiniteSU2OverlapU01 ActualU1PolaritySpectralU01 ActualU1AdmittedPolarityU01
 open ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
@@ -74,12 +74,4 @@
   module
 
-#print axioms actual_chir_star
-#print axioms actual_chir_sq
-#print axioms actual_polarity_square
-#print axioms actual_polarity_star
-#print axioms actual_overlap_star
-#print axioms actual_overlap_GW
-#print axioms actual_overlap_normal
-#print axioms actual_overlap_circle
 end
 end XuGap.ActualU2GWAlgebra
```

### `research/XuGap/ActualU2GaugeMass.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GaugeMass.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GaugeMass.lean
+++ b/src179/research/XuGap/ActualU2GaugeMass.lean
@@ -6,5 +6,5 @@
 namespace XuGap.ActualU2GaugeMass
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU1MatrixSpectralU01 ActualU1GaugeContinuityU01
 variable {n:ℕ} [NeZero n]
@@ -102,11 +102,4 @@
   exact hcU.mul hu
 
-#print axioms bump_nonnegative
-#print axioms collar_nonnegative
-#print axioms gauge_density_nonnegative
-#print axioms collar_identity_positive
-#print axioms identity_gauge_positive
-#print axioms overlap_unitary_factor
-#print axioms massive_positive_isUnit
 end
 end XuGap.ActualU2GaugeMass
```

### `research/XuGap/ActualU2JDet.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2JDet.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2JDet.lean
+++ b/src179/research/XuGap/ActualU2JDet.lean
@@ -1,4 +1,4 @@
 import XuGap.ActualU2SpinReality
-import Mathlib.Data.Matrix.Kronecker
+import Mathlib.LinearAlgebra.Matrix.Kronecker
 set_option linter.unusedSectionVars false
 set_option linter.unnecessarySeqFocus false
@@ -14,6 +14,6 @@
   have he : spinJ = Matrix.reindex finProdFinEquiv finProdFinEquiv T := by
     ext i j
-    fin_cases i <;> fin_cases j <;> norm_num [spinJ,T,M,Matrix.reindex_apply,Matrix.submatrix_apply,
-      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,finProdFinEquiv] <;> rfl
+    fin_cases i <;> fin_cases j <;> simp [spinJ,T,M,Matrix.reindex_apply,Matrix.submatrix_apply,
+      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,finProdFinEquiv,Fin.divNat,Fin.modNat]
   rw [he,Matrix.det_reindex_self,Matrix.det_kronecker]
   simp [M,Matrix.det_fin_two_of]
@@ -54,10 +54,4 @@
   · simp
 
-#print axioms spinJ_det
-#print axioms liftSpin_kronecker
-#print axioms J_det
-#print axioms ordered_J_det
-#print axioms J_real
-#print axioms chir_real
 end
 end XuGap.ActualU2JDet
```

### `research/XuGap/ActualU2OriginalDenominator.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean
+++ b/src179/research/XuGap/ActualU2OriginalDenominator.lean
@@ -51,11 +51,4 @@
   rw [actualU1SourceFunctional,actualU1_empty_word_original_vacuum,div_self (actualU2_original_denominator_nonzero r)]
 
-#print axioms actualU2_flat_vacuum_nonzero
-#print axioms actualU2_original_denominator_positive
-#print axioms actualU2_original_denominator_nonzero
-#print axioms actualU2_original_vacuum_weight_re_nonneg
-#print axioms actualU2_original_vacuum_weight_im_zero
-#print axioms actualU2_original_denominator_real
-#print axioms actualU2_empty_source_normalized
 end
 end XuGap
```

### `research/XuGap/ActualU2PairPfStandard.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PairPfStandard.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PairPfStandard.lean
+++ b/src179/research/XuGap/ActualU2PairPfStandard.lean
@@ -128,9 +128,4 @@
   positivity
 
-#print axioms pair_term
-#print axioms standard_pf_positive
-#print axioms pair_perm_factor
-#print axioms sign_pair_factor
-#print axioms pair_matrix_permuted_entry
 end
 end XuGap.ActualU2PairPfStandard
```

### `research/XuGap/ActualU2PfaffianBinomial.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianBinomial.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianBinomial.lean
+++ b/src179/research/XuGap/ActualU2PfaffianBinomial.lean
@@ -4,5 +4,5 @@
 namespace XuGap.ActualU2PfaffianBinomial
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open Finset HasAntidiagonal ActualFiniteSU2OverlapU01 ActualU1SignScalarU01
 variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
@@ -91,9 +91,4 @@
   exact hc hh
 
-#print axioms binMatrix_abs_summable
-#print axioms binMatrix_square_mul
-#print axioms binMatrix_bilinear
-#print axioms binMatrix_congr_to_C
-#print axioms actual_pledged_pf_nonzero
 end
 end XuGap.ActualU2PfaffianBinomial
```

### `research/XuGap/ActualU2PfaffianCongruence.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianCongruence.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianCongruence.lean
+++ b/src179/research/XuGap/ActualU2PfaffianCongruence.lean
@@ -118,10 +118,4 @@
   rw [hv,mul_comm]
 
-#print axioms bilin_columns
-#print axioms actual_ordered_pf_congr
-#print axioms pairedMultilinear
-#print axioms pairedAlternating
-#print axioms pairedAlternating_apply
-#print axioms actual_pf_alternating
 end
 end XuGap.ActualU2PfaffianCongruence
```

### `research/XuGap/ActualU2PfaffianReal.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianReal.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2PfaffianReal.lean
+++ b/src179/research/XuGap/ActualU2PfaffianReal.lean
@@ -38,7 +38,4 @@
   exact hn t (hm.trans_le ht.1) ht.2 hft
 
-#print axioms actual_pf_conjugate
-#print axioms actual_pf_reality_from_congruence
-#print axioms real_interval_positive
 end
 end XuGap.ActualU2PfaffianReal
```

### `research/XuGap/ActualU2SpinReality.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2SpinReality.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2SpinReality.lean
+++ b/src179/research/XuGap/ActualU2SpinReality.lean
@@ -8,5 +8,5 @@
 namespace XuGap.ActualU2SpinReality
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
 variable {n:ℕ} [NeZero n]
@@ -151,26 +151,4 @@
       _ = _ := by rw [h3,mul_assoc]
 
-#print axioms liftSpin_shift_star_commute
-#print axioms liftSpin_lap_commute
-#print axioms liftSpin_diff_commute
-#print axioms lift_gamma_J
-#print axioms chir_gamma_anti
-#print axioms wilson_H_J_bilinear
-#print axioms liftSpin_transpose
-#print axioms spinJ_transpose
-#print axioms spinJ_square
-#print axioms grading_transpose
-#print axioms grading_spinJ_commute
-#print axioms gamma_transpose_form
-#print axioms gamma_transpose_spinJ
-#print axioms J_transpose
-#print axioms J_square
-#print axioms chir_transpose
-#print axioms chir_J_commute
-#print axioms charge_eq
-#print axioms charge_transpose
-#print axioms shift_real_transpose
-#print axioms lap_transpose
-#print axioms diff_transpose
 end
 end XuGap.ActualU2SpinReality
```

### `research/XuGap/ActualU2VacuumSign.lean`

Origin: `origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2VacuumSign.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u02_original_denominator_20261228/ActualU2VacuumSign.lean
+++ b/src179/research/XuGap/ActualU2VacuumSign.lean
@@ -6,5 +6,5 @@
 namespace XuGap.ActualU2VacuumSign
 noncomputable section
-open scoped Matrix Matrix.L2OpNorm BigOperators
+open scoped Matrix Matrix.Norms.L2Operator BigOperators
 open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2GWAlgebra ActualU2AdmittedSkew
 open ActualU2JDet ActualU2GaugeMass ActualU2PfaffianCongruence ActualU2PfaffianBinomial ActualU2PfaffianReal
@@ -188,22 +188,4 @@
   exact lt_or_eq_of_le hz |>.elim Or.inl (fun h=>Or.inr h.symm)
 
-#print axioms vacuum_mass_continuous
-#print axioms vacuum_im_zero
-#print axioms vacuum_massive_positive_of_orientation
-#print axioms vacuum_massless_nonnegative_of_orientation
-#print axioms ordered_mul
-#print axioms ordered_transpose
-#print axioms ordered_conj
-#print axioms slotCount_even
-#print axioms pf_congr_even
-#print axioms pf_real_even
-#print axioms massive_star
-#print axioms map_star_transpose
-#print axioms charge_real
-#print axioms actual_massive_conj_J
-#print axioms actual_majorana_conj
-#print axioms vacuum_real
-#print axioms overlap_complement_norm
-#print axioms vacuum_massive_nonzero
 end
 end XuGap.ActualU2VacuumSign
```

### `research/XuGap/OriginalU05ActualDeficitRatio851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ActualDeficitRatio851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ActualDeficitRatio851.lean
+++ b/src179/research/XuGap/OriginalU05ActualDeficitRatio851.lean
@@ -28,4 +28,3 @@
       rw [show (H+M+1)*η = (M+1)*η+H*η by ring,Real.exp_add]
       ring
-#print axioms originalU05ActualDeficitRatio851
 end XuGap
```

### `research/XuGap/OriginalU05AdaptiveCalibration851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveCalibration851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveCalibration851.lean
+++ b/src179/research/XuGap/OriginalU05AdaptiveCalibration851.lean
@@ -22,4 +22,3 @@
     linarith
   linarith [hε q hq0]
-#print axioms originalU05AdaptiveCalibration851
 end XuGap
```

### `research/XuGap/OriginalU05AdaptiveLevel851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveLevel851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveLevel851.lean
+++ b/src179/research/XuGap/OriginalU05AdaptiveLevel851.lean
@@ -33,4 +33,3 @@
         have hnn : 0 ≤ R ^ q0 * W := mul_nonneg (pow_nonneg hpos _) (by linarith)
         nlinarith
-#print axioms originalU05AdaptiveLevel851
 end XuGap
```

### `research/XuGap/OriginalU05AdaptiveNormalization851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveNormalization851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveNormalization851.lean
+++ b/src179/research/XuGap/OriginalU05AdaptiveNormalization851.lean
@@ -30,4 +30,3 @@
       rw [Real.rpow_add (by linarith : 0 < W),Real.rpow_one]
       ring
-#print axioms originalU05AdaptiveNormalization851
 end XuGap
```

### `research/XuGap/OriginalU05CurrentFluxTrace851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05CurrentFluxTrace851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05CurrentFluxTrace851.lean
+++ b/src179/research/XuGap/OriginalU05CurrentFluxTrace851.lean
@@ -34,4 +34,3 @@
   simp
   ring
-#print axioms originalU05CurrentFluxTrace851
 end XuGap.NativeSchwartz
```

### `research/XuGap/OriginalU05PeriodicComplement851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05PeriodicComplement851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_sign_log_ratio_trace_20261229/OriginalU05PeriodicComplement851.lean
+++ b/src179/research/XuGap/OriginalU05PeriodicComplement851.lean
@@ -19,4 +19,3 @@
     _ = (∑ j ∈ J, (-r*m*χ j)) • t := by rw [sum_smul]
     _ = (-r*m*V) • t := by rw [←mul_sum,hχ]
-#print axioms originalU05PeriodicComplement851
 end XuGap.NativeSchwartz
```

### `research/XuGap/OriginalU05ShrinkCell851.lean`

Origin: `origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ShrinkCell851.lean`

```diff
--- a/origin/main:n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05ShrinkCell851.lean
+++ b/src179/research/XuGap/OriginalU05ShrinkCell851.lean
@@ -16,4 +16,3 @@
       ((ν+1)*n₀^4*(1/2:ℝ)^4)*((1/3:ℝ)^k)^4 := by ring
     _ ≤ η := (hk k le_rfl).le
-#print axioms originalU05ShrinkCell851
 end XuGap
```

### `research/LatticeGap/Fields.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean
+++ b/src179/research/LatticeGap/Fields.lean
@@ -52,5 +52,5 @@
 /-- The coefficient of a word. -/
 def coeff (l : List Factor) (P : Raw) : ℂ :=
-  FreeAlgebra.equivMonoidAlgebraFreeMonoid P (FreeMonoid.ofList l)
+  (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff (FreeMonoid.ofList l)
 
 /-- Polynomials of dimension at most `n/2` without a constant term. -/
@@ -178,4 +178,6 @@
   Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) =>
       fieldWord U m l.toList.length fun j i => if i = l.toList.get j then 1 else 0) ∘ₗ
+    ({ toFun := MonoidAlgebra.coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
+      MonoidAlgebra ℂ (FreeMonoid (Slot n)) →ₗ[ℂ] (FreeMonoid (Slot n) →₀ ℂ)) ∘ₗ
     (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap
 
```

### `research/LatticeGap/Limit.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean
+++ b/src179/research/LatticeGap/Limit.lean
@@ -79,5 +79,5 @@
 /-- `∂^γ f` for lattice directions `γ`. -/
 def profile (γ : List (Fin 4)) (f : Test) : Test :=
-  γ.foldr (fun μ h => SchwartzMap.pderivCLM ℂ (EuclideanSpace.single (μ + 1) (1 : ℝ)) h) f
+  γ.foldr (fun μ h => LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (μ + 1) (1 : ℝ)) h) f
 
 namespace Renormalization
```

### `research/LatticeGap/Sectors.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean
+++ b/src179/research/LatticeGap/Sectors.lean
@@ -1,3 +1,3 @@
-import LatticeGap.Final
+import LatticeGap.Limit
 
 /-!
@@ -16,4 +16,54 @@
 
 namespace LatticeGap
+
+/-- No field except zero is a number times the identity. (Verbatim from `LatticeGap.Final`.) -/
+def NoNumber (T : Theory) : Prop :=
+  ∀ (V : T.L) (c : ℂ), (∀ (h : Test) v, T.field V h v = (c * ∫ x, h x) • v) → V = 0
+
+/-- Four supercharges with the algebra `{Q, Q*} = a (H + P·σ)`. (Verbatim from `LatticeGap.Final`.) -/
+structure Charges (T : Theory) : Prop where
+  charge_star : ∀ α (v w : T.U.smooth),
+    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
+  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
+  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
+  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
+    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
+  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
+    T.U.lor A (T.Q α v) =
+      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
+  variation : ∀ α V (h : Test),
+    T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
+    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h
+
+/-- The gluino mass is exactly zero on every lattice. (Verbatim from `LatticeGap.Final`.) -/
+def Trajectory.Massless (tr : Trajectory) : Prop := ∀ i N, tr.m i N = 0
+
+/-- One trajectory for each value `x` of the inverse coupling at a fixed length. (Verbatim from `LatticeGap.Final`.) -/
+structure CouplingFamily where
+  lo : ℝ
+  hi : ℝ
+  lt : lo < hi
+  tr : ℝ → Trajectory
+  a_common : ∀ x y, (tr x).a = (tr y).a
+  side_common : ∀ x y, (tr x).side = (tr y).side
+  rate : ∃ c > 0, ∃ C, ∀ i N, ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, x ≤ y →
+    c * (y - x) ≤ (tr y).β i N - (tr x).β i N ∧ (tr y).β i N - (tr x).β i N ≤ C * (y - x)
+
+/-- Keep some of the periods and some of the cutoffs. (Verbatim from `LatticeGap.Final`.) -/
+def Trajectory.sub (tr : Trajectory) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
+    Trajectory where
+  a N := tr.a (c N)
+  a_pos _ := tr.a_pos _
+  a_lim := tr.a_lim.comp hc.tendsto_atTop
+  side i := tr.side (p i)
+  side_lim := tr.side_lim.comp hp.tendsto_atTop
+  lattice i N := tr.lattice (p i) (c N)
+  lattice_side _ _ := tr.lattice_side _ _
+  β i N := tr.β (p i) (c N)
+  β_nonneg _ _ := tr.β_nonneg _ _
+  β_run i := (tr.β_run (p i)).comp hc.tendsto_atTop
+  m i N := tr.m (p i) (c N)
+  m_nonneg _ _ := tr.m_nonneg _ _
+  m_lim i K := (tr.m_lim (p i) K).comp hc.tendsto_atTop
 
 /-- What depends on the vacuum. -/
@@ -216,18 +266,3 @@
   ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0
 
-/-- The clauses together are `SYM`. This is where every clause gets its name. -/
-theorem sym_of_clauses {T : Theory} (l : LabelClauses T) (o : Operators T) (u : VacuumUnique T)
-    (i : FieldInjective T) (e : ∀ n m, Nonempty (T.ShortDistance n m))
-    (r : ∃ S : T.ShortDistance 6 6, T.RingRelation S) (c : Condensate T) : SYM T :=
-  { l.spaces, l.rotations, l.charges, l.multiplet, l.anomaly, o.fields, o.locality, o.relativity,
-    o.charges with
-    curl_exact := l.curl
-    rotation_trivial := l.rotation_trivial
-    stress_charge := o.stress
-    vacuum_unique := u
-    field_injective := i
-    expansion := e
-    ring := r
-    condensate := c }
-
 end LatticeGap
```

### `research/LatticeGap/Checks/Dim.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Dim.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Dim.lean
+++ b/src179/research/LatticeGap/Checks/Dim.lean
@@ -1,3 +1,3 @@
-import LatticeGap.Final
+import LatticeGap.Limit
 
 /-! Labels of bounded dimension form a finite-dimensional space. -/
@@ -40,5 +40,8 @@
   intro l hl
   refine ⟨l.attach.map fun p => ⟨p.1, (weight_le_of_mem p.2).trans hl⟩, ?_, ?_⟩
-  · simpa using (length_le_weight l).trans hl
+  · have hlen : (l.attach.map (fun p => (⟨p.1, (weight_le_of_mem p.2).trans hl⟩ : {p : Factor // p.1.weight ≤ n}))).length ≤ n := by
+      rw [List.length_map, List.length_attach]
+      exact (length_le_weight l).trans hl
+    exact hlen
   · rw [List.map_map]
     exact List.attach_map_subtype_val l
```

### `research/LatticeGap/Checks/Expect.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Expect.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Checks/Expect.lean
+++ b/src179/research/LatticeGap/Checks/Expect.lean
@@ -1,3 +1,3 @@
-import LatticeGap.Final
+import LatticeGap.Limit
 
 /-! The expectation of a product of linear fields is the U01 expectation. -/
@@ -70,8 +70,7 @@
     | cons a l ih => rw [List.map_cons, List.prod_cons, ih, ← map_mul]; rfl
   unfold berezin
-  rw [LinearMap.comp_apply]
-  erw [h1]
-  rw [MonoidAlgebra.of_apply, MonoidAlgebra.single]
-  erw [Finsupp.linearCombination_single]
+  rw [LinearMap.comp_apply, LinearMap.comp_apply]
+  change (Finsupp.linearCombination ℂ _) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) _).coeff = _
+  rw [h1, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
   rw [one_smul]
   erw [fieldWord_cast U m (List.ofFn s) (List.length_ofFn)]
```

### `research/LatticeGap/Root.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Root.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Root.lean
+++ b/src179/research/LatticeGap/Root.lean
@@ -1,4 +1,3 @@
 import LatticeGap.Nodes
-import LatticeGap.ValueSquared
 
 /-!
@@ -16,9 +15,10 @@
 /-- The Berezin integral of the empty word is the Pfaffian. -/
 theorem berezin_one {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : berezin U m 1 = vacuum U m := by
-  have h : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1 =
+  have h : ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1).coeff =
       Finsupp.single (1 : FreeMonoid (Slot n)) (1 : ℂ) := by
     rw [map_one]; rfl
-  rw [berezin, LinearMap.comp_apply]
-  erw [h, Finsupp.linearCombination_single]
+  rw [berezin, LinearMap.comp_apply, LinearMap.comp_apply]
+  change (Finsupp.linearCombination ℂ _) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1).coeff = _
+  rw [h, Finsupp.linearCombination_single]
   rw [one_smul, ← fieldWord_empty]
   congr 1
@@ -46,117 +46,3 @@
     ∀ᵐ a ∂D.μ, p (D.F a).theory
 
-/-- The limit theory of one selection, split into sectors, is a lattice limit. `p` is any further
-property which almost every sector has; it is `Nonfree` in `finalNonfree_of_nodes`. Only one convergent selection is
-needed, so weaker bounds than `UniformBounds` can be used. -/
-theorem existence_with (P : Programme) (p : Theory → Prop)
-    (sel : Nonempty (Selection P.R)) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
-    (u02 : P.VacuumNonzero)
-    (tie : P.Tie) (null : P.NullFields)
-    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
-    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
-    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
-    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors)
-    (extra : P.AlmostEverySector p) :
-    ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
-      ∀ᵐ l ∂v.μ, (SYM (v.T l) ∧ NoNumber (v.T l)) ∧ p (v.T l) := by
-  obtain ⟨s⟩ := sel
-  have hl : LabelClauses (P.limit s).T :=
-    ⟨(fields s).1, (lor s (e0 s)).1, (susy s (e0 s)).1, mult s (e0 s), anom s (e0 s),
-      curl s (e0 s), rotc s (e0 s)⟩
-  have ho : Operators (P.limit s).T :=
-    ⟨(fields s).2, loc s (e0 s), (lor s (e0 s)).2, (susy s (e0 s)).2, stress s (e0 s)⟩
-  obtain ⟨D, hD⟩ := c2 _ hl.spaces hl.rotations hl.charges ho
-  obtain ⟨G, hG, hGm⟩ := c4 _ hl.spaces ho D hD
-  let v : Vacua :=
-    { Λ := D.Λ
-      μ := D.μ
-      prob := D.prob
-      T := fun a => (D.F a).theory
-      read := fun _ => (P.limit s).read
-      W := fun a k V => G a k fun j => (P.limit s).read (V j) }
-  haveI := D.prob
-  refine ⟨P.tr.sub s.p s.c s.hp s.hc, P.R.sub s.p s.c s.hp s.hc, v, ?_, ?_⟩
-  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
-    · obtain ⟨box, hbox⟩ := s.limit
-      refine ⟨box, fun k V f hf => ?_⟩
-      obtain ⟨h1, h2⟩ := hbox k V f hf
-      obtain ⟨g1, g2⟩ := hGm k _ _ (tie.continues s k V) f hf
-      refine ⟨h1, g1, ?_⟩
-      have key : s.S k V f = ∫ x : Fin k → E4, (P.limit s).W k V (euclid x) * ∏ j, f j (x j) := by
-        cases k with
-        | succ k => exact tie.euclidean s k V f hf
-        | zero =>
-          have e1 : s.S 0 V f = 1 := by
-            have b : ∀ᶠ i in atTop, box i 0 V f = 1 := h1.mono fun i hi =>
-              tendsto_nhds_unique hi (tendsto_const_nhds.congr fun N =>
-                (corr_zero _ i N (u02 (s.p i) (s.c N)) V f).symm)
-            exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (b.mono fun i hi => hi.symm))
-          have e2 : (P.limit s).W 0 V (euclid 0) = 1 := by
-            have c := (tie.continues s 0 V).2 f fun j => j.elim0
-            have n1 := ho.fields.vacuum_norm
-            simp only [List.ofFn_zero, List.prod_nil, Module.End.one_apply, Finset.univ_eq_empty,
-              Finset.prod_empty, mul_one, inner_self_eq_norm_sq_to_K, n1] at c
-            have d : ∀ ε : ℝ, (∫ x : Fin 0 → E4, (P.limit s).W 0 V
-                (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0)) =
-                (P.limit s).W 0 V (euclid 0) := by
-              intro ε
-              rw [integral_empty]
-              congr 1
-              funext j
-              exact j.elim0
-            simp only [d] at c
-            have := tendsto_nhds_unique c tendsto_const_nhds
-            simpa using this.symm
-          rw [e1, integral_empty]
-          rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, e2]
-      rw [key, ← g2] at h2
-      exact h2
-    · exact hG.mono fun a h k V => h k _
-    · exact Eventually.of_forall fun a => tie.onto s
-    · exact Eventually.of_forall fun a => tie.dim s
-    · choose σ hσ using fun V => tie.onto s ((P.limit s).T.star ((P.limit s).read V))
-      exact ⟨σ, Eventually.of_forall fun a V => (hσ V).symm⟩
-    · exact fun V => hD.bounded ((P.limit s).read V)
-    · exact Eventually.of_forall fun a => null s
-  · obtain ⟨S, ξ, hS⟩ := ring s (e0 s)
-    have h3 : ∀ᵐ a ∂D.μ, ∀ n m, Nonempty ((D.F a).theory.ShortDistance n m) := by
-      rw [ae_all_iff]; intro n
-      rw [ae_all_iff]; intro m
-      obtain ⟨S₀⟩ := exp s (e0 s) n m
-      exact (c3 _ hl.spaces hl.rotations ho D hD n m S₀).mono fun a ⟨S', _⟩ => ⟨S'⟩
-    filter_upwards [extra s (e0 s) D hD, hD.operators, hD.unique, all s (e0 s) D hD, h3,
-      c3 _ hl.spaces hl.rotations ho D hD 6 6 S] with a hpa hoa hua hfa hea ⟨S', hc, hd⟩
-    have hr := hS.sector (D.F a) S' hc hd
-    have hla := hl.sector (D.F a)
-    exact ⟨⟨sym_of_clauses hla hoa hua hfa.2 hea ⟨S', hr.relation⟩
-      (valueSquared _ hla hoa hua S' ξ hr (xi s (e0 s) S ξ hS)), hfa.1⟩, hpa⟩
-
-theorem existence_of_nodes (P : Programme)
-    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
-    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
-    (tie : P.Tie) (null : P.NullFields)
-    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
-    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
-    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
-    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors) :
-    Existence := by
-  obtain ⟨tr, R, v, hv, h⟩ := existence_with P (fun _ => True) (c1 P.tr P.R u04) c2 c3 c4 u02 tie null fields e0 loc lor susy mult
-    anom stress curl rotc exp ring xi all
-    fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial
-  exact ⟨tr, R, v, hv, h.mono fun _ h => h.1⟩
-
-/-- The proposed target from the nodes, by `GoT.gapOfTheory`. -/
-theorem final_of_nodes (P : Programme)
-    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
-    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
-    (tie : P.Tie) (null : P.NullFields)
-    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
-    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
-    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
-    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors) : Final :=
-  final_of_existence (existence_of_nodes P c1 c2 c3 c4 u02 u04 tie null fields e0 loc lor susy mult
-    anom stress curl rotc exp ring xi all)
-
 end LatticeGap
-
-#print axioms LatticeGap.final_of_nodes
```

### `research/LatticeGap/Xi/Ensemble.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Ensemble.lean
+++ b/src179/research/LatticeGap/Xi/Ensemble.lean
@@ -88,4 +88,6 @@
   Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) =>
       fieldWord U m l.toList.length fun j i => if i = l.toList.get j then 1 else 0) ∘ₗ
+    ({ toFun := MonoidAlgebra.coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
+      MonoidAlgebra ℂ (FreeMonoid (Slot n)) →ₗ[ℂ] (FreeMonoid (Slot n) →₀ ℂ)) ∘ₗ
     (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap
 
```

### `research/LatticeGap/Xi/Nodes.lean`

Origin: `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean
+++ b/src179/research/LatticeGap/Xi/Nodes.lean
@@ -50,5 +50,5 @@
 /-- `∂_μ f` in the coordinates of `E4`. -/
 def partialT (μ : Fin 4) (f : Test) : Test :=
-  SchwartzMap.pderivCLM ℂ (EuclideanSpace.single μ (1 : ℝ)) f
+  LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single μ (1 : ℝ)) f
 
 /-- Compact, disjoint supports in `ℝ⁴`. -/
```

### `research/LatticeDag/CompactDefs.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/CompactDefs.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/CompactDefs.lean
+++ b/src179/research/LatticeDag/CompactDefs.lean
@@ -41,15 +41,3 @@
         ∀ f, Adm ρ ε f → ‖F f‖ ≤ A * semi s f
 
-/-- `Bounds` gives both. -/
-theorem fixed_of_bounds {tr : Trajectory} {R : Renormalization tr} (h : Bounds R) : FixedPeriodBound R := by
-  intro k V ρ ε hε
-  obtain ⟨C, s, h⟩ := h k V ρ ε hε
-  exact h.mono fun i hi => ⟨C, s, hi.mono fun N hN f hf => hN f hf.1 hf.2⟩
-
-theorem limit_of_bounds {tr : Trajectory} {R : Renormalization tr} (h : Bounds R) : LimitBound R := by
-  intro k V ρ ε hε
-  obtain ⟨C, s, h⟩ := h k V ρ ε hε
-  exact ⟨C, s, h.mono fun i hi c hc F hF f hf =>
-    le_of_tendsto (hF f hf).norm ((hc.tendsto_atTop.eventually hi).mono fun N hN => hN f hf.1 hf.2)⟩
-
 end LatticeDag
```

### `research/LatticeDag/Compact.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Compact.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Compact.lean
+++ b/src179/research/LatticeDag/Compact.lean
@@ -202,5 +202,5 @@
       ((mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)) _).trans (hRb q hq)
     calc _ ≤ R * (δ / 2 / R) := mul_le_mul h4 h3 (norm_nonneg _) hR.le
-      _ = δ / 2 := by field_simp; ring
+      _ = δ / 2 := by field_simp
   · have z : ∀ g ∈ D, iteratedFDeriv ℝ q.2 g x = 0 := fun g hg => by
       by_contra h0
@@ -264,10 +264,11 @@
     Continuous fun U : Config n => curvatureCoord U x ρ σ a := by
   unfold curvatureCoord clover
-  refine continuous_const.mul (traceReal_continuous.comp (continuous_const.mul (Continuous.const_smul ?_ _)))
-  exact continuous_finset_sum _ fun p _ =>
+  refine continuous_const.mul (traceReal_continuous.comp (continuous_const.mul
+    (Continuous.const_smul ?_ (1/8 : ℂ))))
+  exact continuous_finsetSum _ fun p _ =>
     (holonomy_continuous _ x).sub (holonomy_continuous _ x).matrix_conjTranspose
 
 theorem wilsonDiff_continuous (μ : Fin 4) : Continuous fun U : Config n => wilsonDiff U μ :=
-  ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose).const_smul _
+  ((shift_continuous (n := n) μ).sub (shift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)
 
 theorem spinDiffs_continuous (ds : List (Fin 4)) : Continuous fun U : Config n => spinDiffs U ds := by
@@ -283,5 +284,5 @@
   | cons μ ds ih =>
     intro x a
-    refine continuous_const.mul (Continuous.sub ?_ ?_) <;> refine continuous_finset_sum _ fun b _ => ?_
+    refine continuous_const.mul (Continuous.sub ?_ ?_) <;> refine continuous_finsetSum _ fun b _ => ?_
     · exact (Complex.continuous_ofReal.comp ((adjColor_continuous a b).comp
         (continuous_apply (x, μ)))).mul (ih (advance x μ) b)
@@ -310,9 +311,9 @@
     Continuous fun U : Config n => (gaugeDensity β U : ℂ) * berezin U m w := by
   simp only [berezin, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
-  refine continuous_finset_sum _ fun l _ => ?_
+  refine continuous_finsetSum _ fun l _ => ?_
   have h := actual_weighted_word_continuous (n := n) β m l.toList.length
     (fun _ j i => if i = l.toList.get j then 1 else 0) continuous_const
     fun U h => XuGap.ActualU1AdmittedPolarityU01.actual_slack_admitted β U h
-  refine (h.const_smul ((FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap w) l)).congr fun U => ?_
+  refine (h.const_smul ((FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap w).coeff l)).congr fun U => ?_
   simp only [smul_eq_mul]
   exact mul_left_comm _ _ _
@@ -329,5 +330,7 @@
     exact (hc.mul (berezin_continuous β m w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
   | zero => simp
-  | add A B _ _ hA hB => simpa only [Pi.add_apply, map_add, mul_add] using hA.add hB
+  | add A B _ _ hA hB =>
+    have := hA.add hB
+    exact this.congr (Filter.Eventually.of_forall fun U => by simp only [Pi.add_apply, map_add, mul_add])
   | smul c A _ hA =>
     simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
@@ -393,5 +396,5 @@
   refine Finset.sum_congr rfl fun x _ => ?_
   rw [← smul_add]
-  simp only [Finsupp.sum, profile_add, SchwartzMap.add_apply, add_smul, Finset.sum_add_distrib]
+  simp only [Finsupp.sum, profile_add, add_apply, add_smul, Finset.sum_add_distrib]
 
 theorem smear_smul_right (i N : ℕ) (c : ℂ) (V : Label) (f : Test) :
@@ -401,5 +404,5 @@
   refine Finset.sum_congr rfl fun x _ => ?_
   rw [smul_comm c]
-  simp only [Finsupp.sum, profile_smul, SchwartzMap.smul_apply, smul_assoc, Finset.smul_sum]
+  simp only [Finsupp.sum, profile_smul, smul_apply, smul_assoc, Finset.smul_sum]
 
 theorem field_eq (i N : ℕ) (V : Label) (f : Test) : R.field i N V f =
```

### `research/LatticeDag/Exchange.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Exchange.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Exchange.lean
+++ b/src179/research/LatticeDag/Exchange.lean
@@ -40,5 +40,5 @@
       τ ⟨x % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩ = ⟨x % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩ := by
     intro x hx hx'
-    apply Perm.viaFintypeEmbedding_apply_not_mem_range
+    apply Perm.viaFintypeEmbedding_apply_notMem_range
     rintro ⟨j, hj⟩
     have := congrArg Fin.val hj
@@ -78,4 +78,6 @@
   Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) => orderedWord (slotCount n) l.toList.length (orderedMatrix M)
       fun j i => if (slotOrder n).symm i = l.toList.get j then 1 else 0) ∘ₗ
+    ({ toFun := MonoidAlgebra.coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
+      MonoidAlgebra ℂ (FreeMonoid (Slot n)) →ₗ[ℂ] (FreeMonoid (Slot n) →₀ ℂ)) ∘ₗ
     (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap
 
@@ -89,5 +91,5 @@
     orderedWord (slotCount n) l.length (orderedMatrix M) fun j i => if (slotOrder n).symm i = l.get j then 1 else 0 := by
   have h : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (mon l) =
-      Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
+      MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℂ) := by
     induction l with
     | nil => rw [mon_nil, map_one]; rfl
@@ -100,7 +102,7 @@
       erw [MonoidAlgebra.single_mul_single]
       rw [one_mul]; rfl
-  rw [berezinOf, LinearMap.comp_apply]
-  erw [h, Finsupp.linearCombination_single]
-  rw [one_smul]; rfl
+  rw [berezinOf, LinearMap.comp_apply, LinearMap.comp_apply]
+  change (Finsupp.linearCombination ℂ _) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (mon l)).coeff = _
+  rw [h, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]; rfl
 
 theorem berezin_mon (U : Config n) (m : ℝ) (l : List (Slot n)) :
@@ -133,7 +135,7 @@
     funext x
     by_cases h1 : x = ⟨l.length, ha⟩
-    · subst h1; simp [σ, List.getD_append_right]
+    · subst h1; simp [σ]
     by_cases h2 : x = ⟨l.length + 1, hb⟩
-    · subst h2; simp [σ, List.getD_append_right]
+    · subst h2; simp [σ]
     rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
     have h1' : x.val ≠ l.length := fun e => h1 (Fin.ext e)
@@ -366,8 +368,2 @@
 end LatticeDag.Exchange
 
-#print axioms LatticeDag.Exchange.exchange
-#print axioms LatticeDag.Exchange.smear_par
-#print axioms LatticeDag.Exchange.expect_of_null
-#print axioms LatticeDag.Exchange.even_comm
-#print axioms LatticeDag.Exchange.odd_comm
-#print axioms LatticeDag.Exchange.berezinOf_odd
```

### `research/LatticeDag/PeriodicAlgebra.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/PeriodicAlgebra.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/PeriodicAlgebra.lean
+++ b/src179/research/LatticeDag/PeriodicAlgebra.lean
@@ -28,5 +28,5 @@
 open XuGap.ActualU1AdjointChordU01 XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
 open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1MatrixSpectralU01 XuGap.ActualU1PolarityConvergenceU01
-open scoped Matrix Matrix.L2OpNorm
+open scoped Matrix Matrix.Norms.L2Operator
 
 variable {n : ℕ} [NeZero n]
@@ -198,11 +198,11 @@
 theorem wilsonH_continuous : Continuous fun U : Config n => Magnetic.wilsonH U := by
   unfold Magnetic.wilsonH Magnetic.wilsonLap Magnetic.wilsonDiff
-  refine continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun μ _ => ?_))
-  exact (continuous_const.sub (((magneticShift_continuous μ).add (magneticShift_continuous μ).matrix_conjTranspose).const_smul _)).add
-    (continuous_const.mul (((magneticShift_continuous μ).sub (magneticShift_continuous μ).matrix_conjTranspose).const_smul _))
+  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun μ _ => ?_))
+  exact (continuous_const.sub (((magneticShift_continuous (n := n) μ).add (magneticShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ))).add
+    (continuous_const.mul (((magneticShift_continuous (n := n) μ).sub (magneticShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)))
 
 theorem gaugeDensity_continuous (β : ℝ) : Continuous (Magnetic.gaugeDensity (n := n) β) := by
   unfold Magnetic.gaugeDensity
-  refine continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun μ _ => continuous_finset_prod _ fun ν _ => ?_
+  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun μ _ => continuous_finsetProd _ fun ν _ => ?_
   have p := (plaquette_continuous (Magnetic.embed x) μ ν).comp (lift_continuous (n := n))
   split
@@ -217,5 +217,5 @@
   unfold extension
   exact continuous_const.mul (continuous_const.add ((((continuous_const.add (continuous_const.mul
-    (polarityExtension_continuous.comp wilsonH_continuous))).const_smul _).const_smul _)))
+    (polarityExtension_continuous.comp wilsonH_continuous))).const_smul (1/2 : ℂ)).const_smul ((1-m:ℝ):ℂ))))
 
 theorem extension_eq {β : ℝ} {U : Config n} (h : Magnetic.gaugeDensity β U ≠ 0) (m : ℝ) :
@@ -229,5 +229,7 @@
     Continuous fun U => Exchange.berezinOf (M U) w := by
   simp only [Exchange.berezinOf, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
-  refine continuous_finset_sum _ fun l _ => Continuous.const_smul (orderedWord_continuous _ _ _ _ ?_ continuous_const) _
+  refine continuous_finsetSum _ fun l _ =>
+    (orderedWord_continuous _ _ _ _ ?_ continuous_const).const_smul
+      (((FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap w).coeff l) : ℂ)
   exact continuous_matrix fun i j => (continuous_apply _).comp ((continuous_apply _).comp hM)
 
@@ -238,5 +240,5 @@
   by_cases h : Magnetic.gaugeDensity β U = 0
   · simp [h]
-  · simp only [Function.comp_apply, extension_eq h, Exchange.magnetic_eq]
+  · simp only [Pi.mul_apply, Function.comp_apply, extension_eq h, Exchange.magnetic_eq]
 
 /-- The integrals in `Magnetic.expect` exist. -/
@@ -250,5 +252,6 @@
     exact (hc.mul (berezin_continuous β m w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
   | zero => simp
-  | add A B _ _ hA hB => simpa only [Pi.add_apply, map_add, mul_add] using hA.add hB
+  | add A B _ _ hA hB =>
+    exact (hA.add hB).congr (Filter.Eventually.of_forall fun U => by simp only [Pi.add_apply, map_add, mul_add])
   | smul c A _ hA =>
     simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
@@ -285,6 +288,14 @@
     exact Compact.good_smul (hc.comp lift_continuous) _
   | zero => simpa using Compact.good_const (n := n) 0
-  | add A B _ _ hA hB => simpa only [Pi.add_apply, map_add] using (Compact.Good n).add_mem hA hB
-  | smul c A _ hA => simpa only [Pi.smul_apply, map_smul] using (Compact.Good n).smul_mem c hA
+  | add A B _ _ hA hB =>
+    have heq : (fun U => Magnetic.down ((A + B) (Magnetic.lift U))) =
+        (fun U => Magnetic.down (A (Magnetic.lift U))) + (fun U => Magnetic.down (B (Magnetic.lift U))) := by
+      funext U; simp [Pi.add_apply, map_add]
+    rw [heq]; exact (Compact.Good n).add_mem hA hB
+  | smul c A _ hA =>
+    have heq : (fun U => Magnetic.down ((c • A) (Magnetic.lift U))) =
+        c • (fun U => Magnetic.down (A (Magnetic.lift U))) := by
+      funext U; simp [Pi.smul_apply, map_smul]
+    rw [heq]; exact (Compact.Good n).smul_mem c hA
 
 theorem coverShift_continuous (μ : Fin 4) : Continuous fun U : Config n => Magnetic.coverShift U μ := by
@@ -299,5 +310,5 @@
   | nil => exact continuous_const
   | cons μ ds ih =>
-    exact (((coverShift_continuous μ).sub (coverShift_continuous μ).matrix_conjTranspose).const_smul _).mul ih
+    exact (((coverShift_continuous (n := n) μ).sub (coverShift_continuous (n := n) μ).matrix_conjTranspose).const_smul (1/2 : ℂ)).mul ih
 
 theorem good_coverFactor (x : Site n) (p : Factor) : (fun U => Magnetic.coverFactor U x p) ∈ Compact.Good n := by
@@ -483,8 +494,2 @@
 end LatticeDag.Periodic
 
-#print axioms LatticeDag.Periodic.slack_bound
-#print axioms LatticeDag.Periodic.good_integrable
-#print axioms LatticeDag.Periodic.corr_label
-#print axioms LatticeDag.Periodic.corr_test
-#print axioms LatticeDag.Periodic.corr_even
-#print axioms LatticeDag.Periodic.corr_odd
```

### `research/LatticeDag/Split/Partition.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean
+++ b/src179/research/LatticeDag/Split/Partition.lean
@@ -9,5 +9,5 @@
 
 noncomputable section
-open MeasureTheory LatticeGap LatticeDag.BoundsSplit XuGap.ActualFiniteSU2OverlapU01
+open MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
 
 namespace LatticeDag.Energy
@@ -65,5 +65,2 @@
 end LatticeDag.Energy
 
-#print axioms LatticeDag.Energy.partitionSize
-#print axioms LatticeDag.Energy.zA_real
-#print axioms LatticeDag.Energy.zP_real
```

### `research/LatticeDag/Energy.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy.lean
+++ b/src179/research/LatticeDag/Energy.lean
@@ -1,37 +1,17 @@
-import LatticeDag.Bounds
-import LatticeDag.Names
-import LatticeDag.OneCoupling
-import LatticeDag.XiSymmetry
-import LatticeGap.Final
+import LatticeGap.Limit
 import LatticeGap.Xi.Ensemble
 
-/-!
-# The vacuum energy is zero
-
-`P.VacuumEnergyZero` from leaves. "Vacuum energy" is OA `overlap_vacuum_energy_zero_dec26.md` (blob d87fb1310b), OA is
-`n1/research/overlap_adjoint_20261205`. Its result holds for **almost every** coupling and along **chosen** periods. So the node is false
-for a general `P`, and the choice is the visible hypothesis `Choice P.tr`.
-
-1. `Z_P` is `LatticeGap.Magnetic.vacuum`, `Z_A` is `denominator`, both at gluino mass 0, on the same lattice and at the same bare
-   coupling. `energy tr i N` is the derivative of `log (Z_P / Z_A)` in the bare coupling, divided by the volume and a universal number.
-2. `choice_of_leaves`: one coupling `δ` for all periods. The order is that of OA `overlap_gap_application_dec27.md` §1: the
-   cutoffs `c`; then functions of `δ` on one interval at each period; then one null set; then `δ`; then the thinned periods. The thinned
-   trajectory has `Choice` and the lower bound of the vacuum that `Bounds.lean` uses.
-3. `vacuumEnergyZero_of_leaves`: `Choice P.tr` gives `EnergyZero` for **every** selection. A selection takes subsequences, and the
-   limits in `Choice` exist along the full sequences (`Choice.sub`).
-
-**No circle.** The notes for `FieldNodes.PointFunctions` and `FieldNodes.Rotations` use zero energy in the form "the Euclidean flux of `J̄`
-around `J` has the value 0" (Forward cone §1, Symmetry Theorem 2). This follows from `Choice P.tr` and `BoxFlux P n`, which speak only about the lattice, and not from
-the node `VacuumEnergyZero` or from a flux at real time. The paper proofs of `BoxFlux` and `OddCurrents` use neither of the two leaves and
-do not assume zero energy. So the order is: `Choice`, `BoxFlux`, then the leaves about the fields, then the node.
--/
-
 noncomputable section
-
 open scoped Topology SchwartzMap InnerProductSpace ENNReal
-open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi
-open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi
+open MeasureTheory Filter Set GoT GoT.Theory LatticeGap XuGap.ActualFiniteSU2OverlapU01
 
 namespace LatticeDag.Energy
+
+/-- Verbatim from `LatticeDag.Bounds` line 687. -/
+def vac (tr : Trajectory) (i N : ℕ) : ℂ := denominator (n := tr.size i N) (tr.β i N) (tr.m i N)
+
+/-- Verbatim from `LatticeDag.Bounds` line 690. -/
+def massless (tr : Trajectory) : Trajectory :=
+  { tr with m := fun _ _ => 0, m_nonneg := fun _ _ => le_rfl, m_lim := fun i K => by simp }
 
 /-! ## The energy density on one lattice -/
@@ -134,315 +114,3 @@
   volume : RatioVolume B
 
-/-- The negative part of the energy tends to 0 in the mean. [Vacuum energy, proof of Proposition 2] -/
-theorem negative_small {B : Boxes fam} (h : FamilyLeaves B) {ε : ℝ} (hε : 0 < ε) :
-    ∀ᶠ i in atTop, ∫ δ in fam.I, max (-B.e i δ) 0 ≤ ε := by
-  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
-  obtain ⟨A, hA⟩ := h.deficits.growth (θ / 2) (by positivity)
-  set A' := max A 1
-  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
-  set ℓ := fam.hi - fam.lo
-  have hℓ : 0 < ℓ := sub_pos.2 fam.lt
-  -- the cut in the deficit
-  have lim : Tendsto (fun K : ℝ => A' * Real.exp (-(θ / 2 * K)) * C.toReal) atTop (𝓝 0) := by
-    have : Tendsto (fun K : ℝ => Real.exp (-(θ / 2 * K))) atTop (𝓝 0) :=
-      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < θ / 2))
-    simpa using (this.const_mul A').mul_const C.toReal
-  obtain ⟨K, hK⟩ := (lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
-  filter_upwards [h.sign K (ε / (2 * ℓ)) (by positivity)] with i hs
-  have mE : AEMeasurable (fun δ => Real.exp (θ * B.H i δ)) (volume.restrict fam.I) :=
-    Real.measurable_exp.comp_aemeasurable ((h.deficits.meas i).const_mul θ)
-  have fin : ∫⁻ δ in fam.I, ENNReal.ofReal (Real.exp (θ * B.H i δ)) < ∞ := (rare i).trans_lt hC.lt_top
-  have iE : Integrable (fun δ => Real.exp (θ * B.H i δ)) (volume.restrict fam.I) :=
-    ⟨mE.aestronglyMeasurable, by
-      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]⟩
-  have bE : ∫ δ in fam.I, Real.exp (θ * B.H i δ) ≤ C.toReal := by
-    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) iE.1]
-    exact ENNReal.toReal_mono hC (rare i)
-  have pt : ∀ᵐ δ ∂volume.restrict fam.I,
-      max (-B.e i δ) 0 ≤ ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by
-    filter_upwards [hs, hA i] with δ h1 h2
-    have pos : 0 < A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by positivity
-    have pos' : 0 < ε / (2 * ℓ) := by positivity
-    refine max_le ?_ (by linarith)
-    rcases le_or_lt (B.H i δ) K with hk | hk
-    · linarith [h1 hk]
-    · have e1 : Real.exp (θ / 2 * B.H i δ) ≤ Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ) := by
-        rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
-      calc -B.e i δ ≤ A * Real.exp (θ / 2 * B.H i δ) := (neg_le_abs _).trans h2
-        _ ≤ A' * (Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ)) :=
-          mul_le_mul (le_max_left _ _) e1 (Real.exp_pos _).le hA'.le
-        _ ≤ _ := by rw [← mul_assoc]; linarith
-  have i1 : Integrable (fun _ : ℝ => ε / (2 * ℓ)) (volume.restrict fam.I) :=
-    integrableOn_const.2 (Or.inr (by simp [Real.volume_Icc]))
-  have ineg : Integrable (fun δ => max (-B.e i δ) 0) (volume.restrict fam.I) :=
-    (h.limits.integrable i).1.neg.sup (integrable_zero _ _ _)
-  calc ∫ δ in fam.I, max (-B.e i δ) 0
-      ≤ ∫ δ in fam.I, (ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * B.H i δ)) :=
-        integral_mono_ae ineg (i1.add (iE.const_mul _)) pt
-    _ = ε / 2 + A' * Real.exp (-(θ / 2 * K)) * ∫ δ in fam.I, Real.exp (θ * B.H i δ) := by
-        rw [integral_add i1 (iE.const_mul _), integral_const_mul]
-        congr 1
-        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Icc_of_le fam.lt.le,
-          smul_eq_mul]
-        change ℓ * (ε / (2 * ℓ)) = ε / 2
-        field_simp
-        ring
-    _ ≤ ε / 2 + A' * Real.exp (-(θ / 2 * K)) * C.toReal := by gcongr
-    _ ≤ ε := by linarith
-
-/-- The energy density tends to 0 in the mean over the couplings. [Vacuum energy (23), (24)] -/
-theorem mean_energy {B : Boxes fam} (h : FamilyLeaves B) :
-    Tendsto (fun i => ∫⁻ δ in fam.I, ‖B.e i δ‖ₑ) atTop (𝓝 0) := by
-  obtain ⟨a, ha, b, rate⟩ := h.limits.rate
-  have hb : 0 < b := ha.trans_le ((rate 0 fam.lo ⟨le_rfl, fam.lt.le⟩).1.trans (rate 0 fam.lo ⟨le_rfl, fam.lt.le⟩).2)
-  have real : Tendsto (fun i => ∫ δ in fam.I, ‖B.e i δ‖) atTop (𝓝 0) := by
-    rw [Metric.tendsto_nhds]
-    intro ε hε
-    filter_upwards [negative_small h (show 0 < a * ε / (8 * b) by positivity),
-      h.volume (a * ε / 2) (by positivity)] with i hn hu
-    have ie := (h.limits.integrable i).1
-    have ineg : Integrable (fun δ => max (-B.e i δ) 0) (volume.restrict fam.I) := ie.neg.sup (integrable_zero _ _ _)
-    have key : a * ∫ δ in fam.I, ‖B.e i δ‖ ≤
-        (∫ δ in fam.I, B.ϰ i δ * B.e i δ) + 2 * b * ∫ δ in fam.I, max (-B.e i δ) 0 := by
-      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h.limits.integrable i).2 (ineg.const_mul _)]
-      refine setIntegral_mono_on (ie.norm.const_mul a) ((h.limits.integrable i).2.add (ineg.const_mul _)) measurableSet_Icc
-        fun δ hδ => ?_
-      obtain ⟨r1, r2⟩ := rate i δ hδ
-      simp only [Real.norm_eq_abs]
-      rcases le_total 0 (B.e i δ) with h0 | h0
-      · rw [abs_of_nonneg h0, max_eq_right (by linarith)]; nlinarith
-      · rw [abs_of_nonpos h0, max_eq_left (by linarith)]; nlinarith
-    have s := h.limits.slope i
-    have h1 := abs_le.1 (hu fam.hi ⟨fam.lt.le, le_rfl⟩)
-    have h2 := abs_le.1 (hu fam.lo ⟨le_rfl, fam.lt.le⟩)
-    have h3 : 2 * b * ∫ δ in fam.I, max (-B.e i δ) 0 ≤ a * ε / 4 := by
-      calc _ ≤ 2 * b * (a * ε / (8 * b)) := by gcongr
-        _ = _ := by field_simp; ring
-    have nn : 0 ≤ ∫ δ in fam.I, ‖B.e i δ‖ := integral_nonneg fun _ => norm_nonneg _
-    rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
-    have : a * ∫ δ in fam.I, ‖B.e i δ‖ < a * ε := by nlinarith [mul_pos ha hε]
-    exact lt_of_mul_lt_mul_left this ha.le
-  have e : ∀ i, ∫⁻ δ in fam.I, ‖B.e i δ‖ₑ = ENNReal.ofReal (∫ δ in fam.I, ‖B.e i δ‖) := fun i =>
-    (ofReal_integral_norm_eq_lintegral_enorm (h.limits.integrable i).1).symm
-  simp only [e]
-  simpa using ENNReal.tendsto_ofReal real
-
-/-- **One coupling and one trajectory.** The trajectory has the couplings of `δ` at **all** periods, the cutoffs `B.c` that were fixed
-before `δ`, and the thinned periods `p`. It has zero energy (`Choice`) and the lower bound of the vacuum of `Bounds.lean` with the scalar
-`B.w`. `S n` are any countably many further conditions that hold for almost every `δ`; the other parts of the DAG put theirs here. -/
-theorem choice_of_leaves {B : Boxes fam} (h : FamilyLeaves B) {S : ℕ → ℝ → Prop}
-    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict fam.I, S n δ) :
-    ∃ δ ∈ fam.I, (∀ n, S n δ) ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
-      Choice ((fam.tr δ).sub p B.c hp B.mono) ∧
-      VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) fun i N => B.w δ (p i) (B.c N) := by
-  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
-  have vol : volume fam.I ≠ 0 := by simp [Real.volume_Icc, fam.lt]
-  obtain ⟨δ, hδ, hS, p, hp, he, K, hK⟩ := one_coupling vol (fun i => (h.limits.integrable i).1.aestronglyMeasurable)
-    h.deficits.meas (mean_energy h) hθ hC rare
-    (S := fun n δ => S n δ ∧
-      Tendsto (fun N => Real.exp (-B.w δ n (B.c N)) * ‖vac (massless (fam.tr δ)) n (B.c N)‖) atTop
-        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.H n δ)))) ∧
-      Tendsto (fun N => Energy.ratio ((fam.tr δ).size n (B.c N)) ((fam.tr δ).β n (B.c N))) atTop
-        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.u n δ)))) ∧
-      Tendsto (fun N => Energy.energy (fam.tr δ) n (B.c N)) atTop (𝓝 (B.e n δ)))
-    (fun n => (cond n).and ((h.limits.vacuum n).and ((h.limits.ratio n).and (h.limits.energy n)))) measurableSet_Icc
-  refine ⟨δ, hδ, fun n => (hS n).1, p, hp, ⟨Eventually.of_forall fun i => ⟨_, Real.exp_pos _, (hS (p i)).2.2.1⟩,
-    fun i => B.e (p i) δ, Eventually.of_forall fun i => (hS (p i)).2.2.2, he⟩, K + 1, Eventually.of_forall fun i => ?_⟩
-  have side : 0 < (fam.tr δ).side (p i) := by
-    rw [← (fam.tr δ).lattice_side (p i) 0]
-    have := ((fam.tr δ).lattice (p i) 0).lower
-    have := (fam.tr δ).a_pos 0
-    positivity
-  have lt : Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) < Real.exp (-((fam.tr δ).side (p i) ^ 4 * B.H (p i) δ)) := by
-    apply Real.exp_lt_exp.2
-    have : (0 : ℝ) < (fam.tr δ).side (p i) ^ 4 := by positivity
-    nlinarith [hK i]
-  filter_upwards [(hS (p i)).2.1.eventually (lt_mem_nhds lt)] with N hN
-  change Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) ≤ ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖
-  have e1 : Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) =
-      Real.exp (B.w δ (p i) (B.c N)) * Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) := by
-    rw [← Real.exp_add]; congr 1; ring
-  rw [e1]
-  calc _ ≤ Real.exp (B.w δ (p i) (B.c N)) *
-        (Real.exp (-B.w δ (p i) (B.c N)) * ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖) :=
-        mul_le_mul_of_nonneg_left hN.le (Real.exp_pos _).le
-    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
-
-/-! ## `Grid` on the thinned trajectory -/
-
-/-- The data of the notes on the thinned trajectory. -/
-def notesSub {tr : Trajectory} (D : Notes tr) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) : Notes (tr.sub p c hp hc) where
-  R := D.R.sub p c hp hc
-  z i N := D.z (p i) (c N)
-  G := D.G
-  θ := D.θ
-  a₀ := D.a₀
-
-/-- `Grid` does not restrict which periods and cutoffs are kept. -/
-theorem grid_sub {tr : Trajectory} {D : Notes tr} (h : Grid D) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
-    Grid (notesSub D p c hp hc) where
-  pos := h.pos
-  sites := hc.tendsto_atTop.eventually h.sites
-  cells x := by
-    obtain ⟨m, h1, h2⟩ := h.cells x
-    exact ⟨m, h1, hp.tendsto_atTop.eventually h2⟩
-
-/-! ## From the lattice number to `EnergyZero` -/
-
-/-- `h` is 1 near the support of `g`. -/
-def Plateau (h g : Test) : Prop :=
-  HasCompactSupport h ∧ ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, h x = 1
-
-variable (P : Programme)
-
-/-- **Inner node**, proved (`boxFlux_of_formula`). At a large fixed period the Euclidean flux of `J̄` around `J` is a bounded number `κ_i` times the energy density times
-`t^μ ∫ g`, up to an error that vanishes with the period. In the notes `κ_i` is, up to a sign, the constant `a` of the algebra and the error is
-zero; the error leaves room for the residual mass and for labels that agree with the currents only in the limit of large periods.
-The statement is about the lattices, the fields `P.R` and the lattice names `n.J`, `n.Jb` of the currents. It does not mention the limit theory, so it
-can be proved before the reconstruction.
-With `Choice P.tr`, as in `final_of_leaves`, the energy tends to 0 and `κ` is bounded, so the leaf is equivalent to: **the lattice flux of `J̄` around `J`
-tends to 0** (`Checks/Trivial.lean`, `boxFlux_iff`). The number `κ_i` is the route of the notes, not extra content.
-The energy is that of mass 0 at the couplings of `P.tr`; the words have the mass of `P.tr` (`BoundsSplit.MassComparison` joins them).
-The notes need at each large period that the limits of `Z_P / Z_A` and of the normalized `Z_A` are positive (`r_i > 0`, `D_i > 0`). The first is a premise
-here. The second is not in `Choice`, because the scalar that normalizes `Z_A` has no definition in Lean. A bounded `κ` needs more: deficits that stay
-bounded along the periods (Vacuum energy (19), (21) bound `a_i` only then). `choice_of_leaves` gives both, as `VacuumLower` with `B.w`, and
-`final_of_family` hands it to the leaves about the programme. So prove this leaf there, not for an arbitrary trajectory with `Choice`.
-The notes have the formula with labels that depend on the period and converge; the step to one pair of labels is not written.
-Source: Vacuum energy §4 Lemma 4 (9)-(12), Proposition 1 (13), (14); OA `overlap_trace_action_dec26.md` Theorem 1 (30);
-OA `overlap_supercharge_algebra_dec25.md` (23), (23b); to the fields of `P.R`: OA `overlap_schedule_older_fields_dec26.md` Theorem 2,
-OA `overlap_schedule_symmetry_dec26.md` §6. That one pair of labels serves all periods is in none of them in this form.
-Owner: nobody. Closest merged: `originalU05CurrentFluxTrace851`; matrix algebra, with the flux and the trace as hypotheses. -/
-def BoxFlux (n : Names) : Prop :=
-  ∃ (κ : ℕ → ℂ) (C : ℝ), (∀ i, ‖κ i‖ ≤ C) ∧
-    ∀ (μ : Fin 4) (α α' : Fin 2) (h g : Test), HasCompactSupport g → Plateau h g → ∀ ε > 0, ∀ᶠ i in atTop, ∀ (r e : ℝ), 0 < r →
-      Tendsto (fun N => ratio (P.tr.size i N) (P.tr.β i N)) atTop (𝓝 r) → Tendsto (energy P.tr i) atTop (𝓝 e) →
-      ∀ᶠ N in atTop,
-        ‖∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![partialT ν h, g] - κ i * e * tm μ α α' * ∫ x, g x‖ ≤ ε
-
-/-- The currents are odd and `J̄` is conserved. -/
-def OddConserved (T : Theory) : Prop :=
-  (∀ μ α, T.par (T.J μ α) = -T.J μ α ∧ T.par (T.Jb μ α) = -T.Jb μ α) ∧ ∀ α, ∑ μ, T.der μ (T.Jb μ α) = 0
-
-/-- **Inner node**, proved (`oddCurrents_of_conserved`). The supercurrents are fermions and `J̄` is conserved, without the premise `EnergyZero`. `Charges.conserved_of_leaves` has this
-premise and must not be used here.
-Source: OA `overlap_schedule_symmetry_dec26.md` Lemma 1 (a), by OA "Both deletions" (7); neither assumes zero energy.
-Owner: nobody. Closest merged: `overlap_current_conservation_20261230` (#1737), from the charges and with zero energy. -/
-def OddCurrents : Prop := ∀ s, OddConserved (P.limit s).T
-
-/-- **Leaf. Closed: no lattice.** The vacuum value of the anticommutator of the charge of `J̄` with `J` at real time is the
-Euclidean flux of `J̄` around `J`. Both sides are a constant times `∫ g`. The sign is `+` because time grows from left to right in `euclid`.
-Clauses of the reconstruction that are used: `value` and `continues` (the two-point function at Euclidean and at real points), `der`,
-`locality` (the edge of `f` does not matter, as `2ρ + τ < r`), translations, and the exchange of odd labels in `PointClauses`.
-Source: OA `overlap_locality_dec26.md` Theorem 2 (5) with (6) of its proof, at the vacuum and with `O = J`; in this geometry OA
-`overlap_schedule_operators_dec26.md` Theorem 4 (b) (9). Both notes assume zero energy; here the clauses in `Axioms` and `Built` that they get from it are
-premises. The step (6) does not use the value of the energy, and the leaf must not get the premise `e = 0`. Owner: upstream, claimed on #1686 on 2026-12-30. Closest merged: `actualRNGraphLaw_local`. -/
-def FluxAtRealTime : Prop :=
-  ∀ S G o M, Axioms S G o → Built S G o M → OddConserved M.T →
-    ∀ (V Vb : Fin 4 → Fin 2 → Label), (∀ μ α, M.read (V μ α) = M.T.J μ α ∧ M.read (Vb μ α) = M.T.Jb μ α) →
-    ∀ (α' : Fin 2) (μ : Fin 4) (α : Fin 2) (g f h : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r → ChargeProfile τ r f →
-      Plateau h g →
-      ⟪(M.T.Ω : M.T.H), ((M.T.field (M.T.Jb 0 α') f * M.T.field (M.T.J μ α) g +
-        M.T.field (M.T.J μ α) g * M.T.field (M.T.Jb 0 α') f) M.T.Ω : M.T.H)⟫_ℂ =
-      ∑ ν, ∫ x : Fin 2 → E4, G 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j)
-
-/-- The support of a test function in a diamond is compact. -/
-theorem compact_of_diamond {ρ : ℝ} {g : Test} (hg : InDiamond ρ g) : HasCompactSupport g := by
-  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
-    ((Metric.isBounded_closedBall (x := (0 : E4)) (r := 2 * |ρ|)).subset fun x hx => ?_)
-  have h := hg x hx
-  have h0 := Real.sqrt_nonneg (spaceSq x)
-  have hs : 0 ≤ spaceSq x := by unfold spaceSq; positivity
-  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) h
-  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, abs_of_pos hρ]
-  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
-  have e : ∑ i, ‖x i‖ ^ 2 = |x 0| ^ 2 + √(spaceSq x) ^ 2 := by
-    rw [Real.sq_sqrt hs, Fin.sum_univ_succ]
-    simp [spaceSq, Real.norm_eq_abs, sq_abs]
-  rw [e]
-  nlinarith [abs_nonneg (x 0)]
-
-theorem exists_plateau {g : Test} (hg : HasCompactSupport g) : ∃ h, Plateau h g := by
-  obtain ⟨O, hO, hgO, hc⟩ := exists_isOpen_superset_and_isCompact_closure hg.isCompact
-  obtain ⟨χ, cs, -, one, -⟩ := VectorMeasure.exists_bump hc isOpen_univ (subset_univ _)
-  refine ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ, cs.comp_left (g := Complex.ofRealCLM) (by simp), O, hO, hgO, fun x hx => ?_⟩
-  simp [one x (subset_closure hx)]
-
-/-- The derivatives of a plateau are away from `g`. -/
-theorem separated {h g : Test} (hg : HasCompactSupport g) (hp : Plateau h g) (ν : Fin 4) : Sp ![partialT ν h, g] := by
-  obtain ⟨hc, O, hO, hgO, one⟩ := hp
-  have sub : tsupport (partialT ν h) ⊆ tsupport h := by
-    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
-    by_contra hn
-    refine hx ?_
-    have z : (h : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 0 := not_mem_tsupport_iff_eventuallyEq.1 hn
-    simp [partialT, SchwartzMap.pderivCLM_apply, z.fderiv_eq]
-  have off : tsupport (partialT ν h) ⊆ Oᶜ := by
-    refine closure_minimal (fun x hx hxO => hx ?_) hO.isClosed_compl
-    have z : (h : E4 → ℂ) =ᶠ[𝓝 x] fun _ => 1 := eventually_of_mem (hO.mem_nhds hxO) one
-    simp [partialT, SchwartzMap.pderivCLM_apply, z.fderiv_eq]
-  have dis : Disjoint (tsupport (partialT ν h)) (tsupport g) :=
-    disjoint_of_subset off hgO disjoint_compl_left
-  refine ⟨fun j => ?_, fun i j hij => ?_⟩
-  · fin_cases j
-    · exact hc.of_isClosed_subset (isClosed_tsupport _) sub
-    · exact hg
-  · fin_cases i <;> fin_cases j
-    · exact absurd rfl hij
-    · exact dis
-    · exact dis.symm
-    · exact absurd rfl hij
-
-variable {P}
-
-/-- **Node `VacuumEnergyZero`.** `Choice P.tr` is the choice of couplings and periods. The other hypotheses are leaves; `SeparatedWords`
-and the leaves in `Built` are the ones that `Root.lean` has already. `named` ties the currents of the limit theory to the lattice fields in `BoxFlux`. -/
-theorem vacuumEnergyZero_of_leaves {E : Euclid P} {n : Names} (choice : Choice P.tr) (named : Named P n) (box : BoxFlux P n) (odd : OddCurrents P)
-    (real : FluxAtRealTime) (words : SeparatedWords P E) (fields : LatticeFacts P E) (closed : ClosedLeaves)
-    (chosen : Chosen P E) : P.VacuumEnergyZero := by
-  intro s α' μ α g f ρ τ r hg hr hf
-  obtain ⟨κ, C, hκ, flux⟩ := box
-  set V := n.J with hV
-  set Vb := n.Jb with hVb
-  have reads (μ α) : (P.limit s).read (V μ α) = (P.limit s).T.J μ α ∧ (P.limit s).read (Vb μ α) = (P.limit s).T.Jb μ α :=
-    ⟨(named s).J μ α, (named s).Jb μ α⟩
-  have cg := compact_of_diamond hg
-  obtain ⟨h, hh⟩ := exists_plateau cg
-  have ax : Axioms s.S (E.G s) (E.o s) :=
-    ⟨fields.points s, fields.trans s, fields.rot s, fields.der s, fields.refl s, fields.bound s⟩
-  rw [real _ _ _ _ ax (built fields closed chosen s) (odd s) V Vb reads α' μ α g f h ρ τ r hg hr hf hh]
-  -- the flux goes to zero, by the choice of the trajectory
-  obtain ⟨e, he, he0⟩ := choice.energy
-  have z : Tendsto (fun i => κ (s.p i) * (e (s.p i) : ℂ) * tm μ α α' * ∫ x, g x) atTop (𝓝 0) := by
-    have h0 : Tendsto (fun i => (e (s.p i) : ℂ)) atTop (𝓝 0) := by
-      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp (he0.comp s.hp.tendsto_atTop)
-    have h1 : Tendsto (fun i => κ (s.p i) * (e (s.p i) : ℂ)) atTop (𝓝 0) := by
-      have h2 : Tendsto (fun i => C * ‖(e (s.p i) : ℂ)‖) atTop (𝓝 0) := by simpa using h0.norm.const_mul C
-      exact squeeze_zero_norm (fun i => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hκ _) (norm_nonneg _))) h2
-    simpa using (h1.mul_const (tm μ α α')).mul_const (∫ x, g x)
-  -- and it converges to the point functions
-  rw [← norm_le_zero_iff]
-  refine le_of_forall_pos_le_add fun ε hε => ?_
-  rw [zero_add]
-  obtain ⟨i, h1, h2, ⟨r, h3, h4⟩, h5, h6⟩ := ((s.hp.tendsto_atTop.eventually (flux μ α α' h g cg hh (ε / 4) (by positivity))).and
-    ((s.hp.tendsto_atTop.eventually he).and ((s.hp.tendsto_atTop.eventually choice.ratio).and
-      ((eventually_all.2 fun ν => words s 2 ![Vb ν α', V μ α] ![partialT ν h, g] (separated cg hh ν) (ε / 16) (by positivity)).and
-        ((Metric.tendsto_nhds.1 z) (ε / 4) (by positivity)))))).exists
-  obtain ⟨N, h7, h8⟩ := ((s.hc.tendsto_atTop.eventually (h1 r _ h3 h4 h2)).and
-    (eventually_all.2 h5)).exists
-  rw [dist_zero_right] at h6
-  have h9 : ‖∑ ν, (P.R.corr (s.p i) (s.c N) ![Vb ν α', V μ α] ![partialT ν h, g] -
-      ∫ x : Fin 2 → E4, E.G s 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j))‖ ≤ ε / 4 :=
-    (norm_sum_le_of_le _ fun ν _ => (h8 ν).le).trans (by simp; linarith)
-  rw [Finset.sum_sub_distrib] at h9
-  generalize ∑ ν, P.R.corr (s.p i) (s.c N) ![Vb ν α', V μ α] ![partialT ν h, g] = a at h7 h9
-  generalize κ (s.p i) * (e (s.p i) : ℂ) * tm μ α α' * ∫ x, g x = b at h6 h7
-  have t1 := norm_sub_norm_le a b
-  have t2 := norm_le_norm_add_norm_sub a
-    (∑ ν, ∫ x : Fin 2 → E4, E.G s 2 x ![Vb ν α', V μ α] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j))
-  linarith
-
 end LatticeDag.Energy
-
-#print axioms LatticeDag.Energy.choice_of_leaves
-#print axioms LatticeDag.Energy.grid_sub
-#print axioms LatticeDag.Energy.vacuumEnergyZero_of_leaves
```

### `research/LatticeDag/Energy/Family.lean`

Origin: `origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean`

```diff
--- a/origin/main:n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean
+++ b/src179/research/LatticeDag/Energy/Family.lean
@@ -1,4 +1,3 @@
 import LatticeDag.Energy
-import LatticeDag.TwistedReal
 import XuGap.ActualU2OriginalDenominator
 
@@ -17,5 +16,5 @@
 
 open scoped Topology ENNReal
-open MeasureTheory Filter Set LatticeGap LatticeDag.BoundsSplit
+open MeasureTheory Filter Set LatticeGap
 open XuGap.ActualFiniteSU2OverlapU01
 
```

### `research/Recon/Proof/Partition.lean`

Origin: `origin/main:n1/research/reconstruction_leaves_20261230/Recon/Proof/Partition.lean`

```diff
--- a/origin/main:n1/research/reconstruction_leaves_20261230/Recon/Proof/Partition.lean
+++ b/src179/research/Recon/Proof/Partition.lean
@@ -10,5 +10,5 @@
 
 noncomputable section
-open MeasureTheory LatticeGap LatticeDag LatticeDag.Energy LatticeDag.BoundsSplit XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
+open MeasureTheory LatticeGap LatticeDag LatticeDag.Energy XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
 
 namespace Recon.Partition
@@ -28,5 +28,5 @@
 theorem exp_integrable (hs : Measurable s) (hS : ∀ x, |s x| ≤ S) (hG : Integrable G μ) (β : ℂ) :
     Integrable (fun x => Complex.exp (β * s x) * G x) μ :=
-  hG.bdd_mul' (exp_meas hs β).aestronglyMeasurable (Filter.Eventually.of_forall (exp_bound hS β))
+  hG.bdd_mul (exp_meas hs β).aestronglyMeasurable (Filter.Eventually.of_forall (exp_bound hS β))
 
 /-- The factor `exp (β s)` is bounded with a bounded inverse, so it does not change integrability. -/
@@ -43,5 +43,5 @@
   · intro β
     refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun β x => Complex.exp (β * s x) * s x * G x)
-      (bound := fun x => Real.exp ((‖β‖ + 1) * S) * S * ‖G x‖) one_pos
+      (bound := fun x => Real.exp ((‖β‖ + 1) * S) * S * ‖G x‖) (Metric.ball_mem_nhds β one_pos)
       (Filter.Eventually.of_forall fun b => (exp_integrable hs hS hG b).aestronglyMeasurable) (exp_integrable hs hS hG β)
       (((exp_meas hs β).mul (Complex.measurable_ofReal.comp hs)).aestronglyMeasurable.mul hG.aestronglyMeasurable)
@@ -89,5 +89,5 @@
   have hc : Continuous fun U => action (p U) := by
     unfold action
-    refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ => continuous_finset_sum _ fun ν _ => ?_
+    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
     split_ifs
     · exact (traceReal_continuous.comp (hp x μ ν)).div_const 2
@@ -106,3 +106,2 @@
 
 example : LatticeDag.Energy.PartitionHolomorphic := Recon.partitionHolomorphic
-#print axioms Recon.partitionHolomorphic
```

## Unchanged Verbatim Files

- `research/GoT/Defs.lean` ← `e8e5cee6181cc5de660a0b08ad5dfac4c3384870:n1/research/target_free_flux_20261231/research/GoT/Defs.lean`
- `research/TargetFreeFlux/RadialRawCore.lean` ← `src173/TargetFreeFlux/RadialRawCore.lean`
- `research/TargetFreeFlux/FreeGaussianPoint.lean` ← `src173/TargetFreeFlux/FreeGaussianPoint.lean`
- `research/TargetFreeFlux/FreeGaussianData.lean` ← `src173/TargetFreeFlux/FreeGaussianData.lean`
- `research/TargetFreeFlux/FreeGaussianSmooth.lean` ← `src173/TargetFreeFlux/FreeGaussianSmooth.lean`
- `research/ChargeCalibration/Calibration.lean` ← `src173/ChargeCalibration/Calibration.lean`
- `research/ChargeCalibration/Clifford.lean` ← `src173/ChargeCalibration/Clifford.lean`
- `research/ChargeCalibration/Current.lean` ← `src173/ChargeCalibration/Current.lean`
- `research/ChargeCalibration/Flux.lean` ← `src173/ChargeCalibration/Flux.lean`
- `research/ChargeCalibration/FrameChange.lean` ← `src173/ChargeCalibration/FrameChange.lean`
- `research/ChargeCalibration/FreeInput.lean` ← `src173/ChargeCalibration/FreeInput.lean`
- `research/ChargeCalibration/FreeKernel.lean` ← `src173/ChargeCalibration/FreeKernel.lean`
- `research/ChargeCalibration/Mixing.lean` ← `src173/ChargeCalibration/Mixing.lean`
- `research/ChargeCalibration/Normal.lean` ← `src173/ChargeCalibration/Normal.lean`
- `research/ChargeCalibration/Normalization.lean` ← `src173/ChargeCalibration/Normalization.lean`
- `research/ChargeCalibration/Reference.lean` ← `src173/ChargeCalibration/Reference.lean`
- `research/ChargeCalibration/Reflection.lean` ← `src173/ChargeCalibration/Reflection.lean`
- `research/ChargeCalibration/Relative.lean` ← `src173/ChargeCalibration/Relative.lean`
- `research/ChargeCalibration/Sandwich.lean` ← `src173/ChargeCalibration/Sandwich.lean`
- `research/ChargeCalibration/Smear.lean` ← `src173/ChargeCalibration/Smear.lean`
- `research/ChargeCalibration/SmearedCurrent.lean` ← `src173/ChargeCalibration/SmearedCurrent.lean`
- `research/ChargeCalibration/SmearedPair.lean` ← `src173/ChargeCalibration/SmearedPair.lean`
- `research/ChargeCalibration/Spin.lean` ← `src173/ChargeCalibration/Spin.lean`
- `research/ChargeCalibration/Stability.lean` ← `src173/ChargeCalibration/Stability.lean`
- `research/ChargeCalibration/WickCurrent.lean` ← `src173/ChargeCalibration/WickCurrent.lean`
- `research/ChargeCalibration/WickPair.lean` ← `src173/ChargeCalibration/WickPair.lean`
- `research/LatticeGap/Nodes.lean` ← `origin/main:n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean`
