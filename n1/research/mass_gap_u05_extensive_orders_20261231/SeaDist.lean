import LinkVolume.SlackDist
import LinkVolume.WilsonDist

/-! Uniform operator estimates for the admitted binomial sign and overlap. The chord bound holds on every lattice. -/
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

theorem polarity_dist (h : gaugeDensity β U ≠ 0) (e : gaugeDensity β V ≠ 0) :
    ‖polarity (wilsonH U) - polarity (wilsonH V)‖ ≤ 32832*‖wilsonH U - wilsonH V‖ := by
  let X := wilsonH U
  let Y := wilsonH V
  let B := binMatrix (slack X)
  let C := binMatrix (slack Y)
  change ‖((1/16:ℂ) • X)*B - ((1/16:ℂ) • Y)*C‖ ≤ 32832*‖X-Y‖
  rw [smul_mul_assoc,smul_mul_assoc,← smul_sub,norm_smul,
    show X*B-Y*C = (X-Y)*B+Y*(B-C) by rw [sub_mul,mul_sub]; abel]
  have s : ‖(X-Y)*B‖ ≤ ‖X-Y‖*1024 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (series_size h) (norm_nonneg _))
  have t : ‖Y*(B-C)‖ ≤ 8*(65536*‖X-Y‖) :=
    (norm_mul_le _ _).trans (mul_le_mul (wilson_size e) (series_dist h e)
      (norm_nonneg _) (by norm_num))
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add s t))
    (norm_nonneg _)).trans_eq
  norm_num
  ring

theorem overlap_dist (h : gaugeDensity β U ≠ 0) (e : gaugeDensity β V ≠ 0) :
    ‖overlap U - overlap V‖ ≤ 16416*‖wilsonH U - wilsonH V‖ := by
  rw [overlap,overlap,← smul_sub,add_sub_add_left_eq_sub,← mul_sub,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [chir_size,one_mul]
  exact (mul_le_mul_of_nonneg_left (polarity_dist h e) (norm_nonneg _)).trans_eq
    (by norm_num; ring)

theorem sea_dist (h : gaugeDensity β U ≠ 0) (d : 0 ≤ δ) (e : near U δ) :
    ‖overlap U - overlap (identityConfig n)‖ ≤ 393984*δ := by
  apply (overlap_dist h (identity_gauge_positive β).ne').trans
  exact (mul_le_mul_of_nonneg_left (wilson_dist d e) (by norm_num)).trans_eq (by ring)

#print axioms LinkVolume.polarity_dist
#print axioms LinkVolume.overlap_dist
#print axioms LinkVolume.sea_dist

end LinkVolume
end
