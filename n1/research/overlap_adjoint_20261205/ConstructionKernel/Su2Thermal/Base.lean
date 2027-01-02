import Su2Construction.Spatial

/-! Original inputs shared by the rectangular and equal-period tests.
The spin and color matrices, SU(2) Haar law, cutoff and dimension-independent
Berezin and Gram theorems are the same objects in both readings. -/
namespace Thermal

structure Shape where
  space : ℕ
  time : ℕ
  spatial : NeZero space
  temporal : NeZero time

instance (n : Shape) : NeZero n.space := n.spatial
instance (n : Shape) : NeZero n.time := n.temporal

def axis (n : Shape) (j : Fin 4) := if j = 3 then n.time else n.space

instance (n : Shape) (j : Fin 4) : NeZero (axis n j) := by
  unfold axis
  split <;> infer_instance

namespace ActualFiniteBerezinU01
end ActualFiniteBerezinU01
namespace ActualFiniteSU2OverlapU01
export XuGap.ActualFiniteSU2OverlapU01 (
  Mat2 SU2 adjColor chargeSpin collar fundamental gammaSpin gaugeHaar gradingSpin masslessTuning
  orderedWord pfaffianOrdered plaquetteWeight signCoeff spinJ)
end ActualFiniteSU2OverlapU01

namespace ActualMicroscopicRowsU01
export XuGap.ActualMicroscopicRowsU01 (
  Step)
end ActualMicroscopicRowsU01

namespace ActualSU2HaarU01
export XuGap.ActualSU2HaarU01 (
  Mat2 SU2 haar)
end ActualSU2HaarU01

namespace ActualU1AdjointAlgebraU01
export XuGap.ActualU1AdjointAlgebraU01 (
  adMatrix adjoint_inverse adjoint_mul adjoint_unitaryL adjoint_unitaryR fund_one)
end ActualU1AdjointAlgebraU01

namespace ActualU1AdjointChordU01
export XuGap.ActualU1AdjointChordU01 (
  adjoint_chord_le)
end ActualU1AdjointChordU01

namespace ActualU1AdmittedPolarityU01
end ActualU1AdmittedPolarityU01
namespace ActualU1BlockShiftU01
export XuGap.ActualU1BlockShiftU01 (
  blockShift blockShift_mul blockShift_norm_le blockShift_one blockShift_star blockShift_sub
  blockShift_unitaryL blockShift_unitaryR)
end ActualU1BlockShiftU01

namespace ActualU1GaugeAdmissionU01
export XuGap.ActualU1GaugeAdmissionU01 (
  collar_chord_lt fund_inv fund_mul)
end ActualU1GaugeAdmissionU01

namespace ActualU1GaugeContinuityU01
export XuGap.ActualU1GaugeContinuityU01 (
  collar_continuous fundamental_continuous traceReal_continuous)
end ActualU1GaugeContinuityU01

namespace ActualU1MatrixSpectralU01
export XuGap.ActualU1MatrixSpectralU01 (
  Op unitary_norm)
end ActualU1MatrixSpectralU01

namespace ActualU1PolarityConvergenceU01
export XuGap.ActualU1PolarityConvergenceU01 (
  eigen_abs_le_norm hermitian_gap_from_slack signCoeff_le_one signCoeff_nonneg slack_norm_from_gram)
end ActualU1PolarityConvergenceU01

namespace ActualU1PolaritySpectralU01
export XuGap.ActualU1PolaritySpectralU01 (
  scalar_sign_eval spec spec_mul spec_one spec_pow spec_smul spec_sub spec_summation)
end ActualU1PolaritySpectralU01

namespace ActualU1ResidualStage
export XuGap.ActualU1ResidualStage (
  D mass read reference)
end ActualU1ResidualStage

namespace ActualU1SignScalarU01
export XuGap.ActualU1SignScalarU01 (
  bin bin_summable)
end ActualU1SignScalarU01

namespace ActualU1SourceWellDefinedU01
export XuGap.ActualU1SourceWellDefinedU01 (
  adjColor_continuous orderedWord_continuous)
end ActualU1SourceWellDefinedU01

namespace ActualU1WilsonFrameU01
export XuGap.ActualU1WilsonFrameU01 (
  FiberM SpinM fiberColor fiberColor_mul fiberColor_norm_le fiberColor_one fiberColor_star
  fiberColor_sub fiberSpin fiberSpin_mul fiberSpin_one fiberSpin_star fiber_spin_color_commute
  gamma_cliff gamma_sq gamma_star grading_gamma grading_sq grading_star)
end ActualU1WilsonFrameU01

namespace ActualU1WilsonGapAlgebraU01
export XuGap.ActualU1WilsonGapAlgebraU01 (
  Op Switch WilsonFrame)
end ActualU1WilsonGapAlgebraU01

namespace ActualU2AdmittedSkew
end ActualU2AdmittedSkew
namespace ActualU2ChargeOrientation
end ActualU2ChargeOrientation
namespace ActualU2GWAlgebra
end ActualU2GWAlgebra
namespace ActualU2GaugeMass
export XuGap.ActualU2GaugeMass (
  collar_identity_positive)
end ActualU2GaugeMass

namespace ActualU2JDet
end ActualU2JDet
namespace ActualU2PfaffianBinomial
end ActualU2PfaffianBinomial
namespace ActualU2PfaffianCongruence
end ActualU2PfaffianCongruence
namespace ActualU2PfaffianReal
end ActualU2PfaffianReal
namespace ActualU2SpinReality
export XuGap.ActualU2SpinReality (
  J)
end ActualU2SpinReality

namespace ActualU2VacuumSign
export XuGap.ActualU2VacuumSign (
  pf_congr_even vacuum_real)
end ActualU2VacuumSign

namespace OriginalMeasure
export XuGap.OriginalMeasure (
  Kernel PairedFrame Row Rows Skew SlotPerm SpinReality SpinSwap alternatingWord appendRows
  append_left append_right basisRow calibrated_real changeRows chargePairs charge_entries charge_sq
  collar_at_one contact_all first gauge_full insertion linearWord localSlot local_pair orientation
  paired_eval pairing pfaffian_ne_iff plaquette_nonneg posAt posAt_val real_gamma real_grading
  second skew_charge spinSwap spin_entry word_congruence word_empty_degree)
end OriginalMeasure

namespace OriginalMeasure.Occupied
export XuGap.OriginalMeasure.Occupied (
  Bra Ket Test blade blade_append blade_nil gen pairing raw)
end OriginalMeasure.Occupied

namespace SeaRoots
export XuGap.SeaRoots (
  change rotated_collar rotated_trace)
end SeaRoots

namespace SeaRows
export XuGap.SeaRows (
  Row charge_inverse circle contact cost density_eq evaluate links mass_integrable oriented raw
  real_diagonal second test_add test_mul test_sum variation)
end SeaRows

namespace Su2Construction
export XuGap.Su2Construction (
  AntiLift blade_append blade_basis blade_head blade_span cost_four cost_mono cost_nonneg cost_split
  cut_blade dual_bound high_blade liftReverse lift_blade lift_reverse_blade pair_cost row_operator
  slot_length wind_bound wind_sub wind_sum wind_summable)
end Su2Construction

namespace Su2Construction.Torus
export XuGap.Su2Construction.Torus (
  orderedWord_neg orderedWord_rev orderedWord_star sign_rev)
end Su2Construction.Torus

namespace WardGram
export XuGap.WardGram (
  block_unit border continuous_border energy energy_rows energy_transpose left len len_nonneg
  len_normalized len_smul len_sq normalized pair recover restore right rows_border solved_uniform
  two_lower two_upper)
end WardGram

end Thermal
