import LinkVolume.InverseBinomial

/-! Quantitative dependence of the slack and its binomial series on any two admitted Wilson matrices. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical

theorem wilson_size (h : gaugeDensity β U ≠ 0) : ‖wilsonH U‖ ≤ 8 := by
  apply norm_from_square _ (by norm_num)
  exact (XuGap.ActualU1PolaritySpectralU01.actual_wilson_norm_bound β U h).trans
    (by norm_num)

theorem slack_dist (h : gaugeDensity β U ≠ 0) (e : gaugeDensity β V ≠ 0) :
    ‖slack (wilsonH U) - slack (wilsonH V)‖ ≤ ‖wilsonH U - wilsonH V‖/16 := by
  rw [slack,slack,sub_sub_sub_cancel_left, norm_sub_rev,← smul_sub,norm_smul]
  have w := diff_cost (wilson_size h) (wilson_size e) (by norm_num) 2
  apply (mul_le_mul_of_nonneg_left w (norm_nonneg _)).trans_eq
  norm_num
  ring

theorem series_dist (h : gaugeDensity β U ≠ 0) (e : gaugeDensity β V ≠ 0) :
    ‖binMatrix (slack (wilsonH U)) - binMatrix (slack (wilsonH V))‖ ≤
      65536 * ‖wilsonH U - wilsonH V‖ := by
  apply (binom_dist (actual_slack_admitted β U h) (actual_slack_admitted β V e)
    (by norm_num) (by norm_num)).trans
  apply (div_le_div_of_nonneg_right (slack_dist h e) (sq_nonneg _)).trans_eq
  ring

theorem series_size (h : gaugeDensity β U ≠ 0) :
    ‖binMatrix (slack (wilsonH U))‖ ≤ 1024 :=
  (binom_size (actual_slack_admitted β U h) (by norm_num)).trans_eq (by norm_num)

#print axioms LinkVolume.wilson_size
#print axioms LinkVolume.slack_dist
#print axioms LinkVolume.series_dist
#print axioms LinkVolume.series_size

end LinkVolume
end
