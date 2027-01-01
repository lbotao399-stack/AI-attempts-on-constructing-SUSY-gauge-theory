import LinkVolume.Series

/-! The inverse square-root factor has a contractive inverse on admitted fields. This keeps small flat eigenvalues quantitative. -/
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

omit [NeZero n] in
theorem norm_from_square (h : ‖A‖^2 ≤ r^2) (p : 0 ≤ r) : ‖A‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg _) p).mp h

theorem unscaled_square (h : gaugeDensity β U ≠ 0) :
    ‖1-slack (wilsonH U)‖ ≤ 1 := by
  rw [slack,sub_sub_cancel,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)).trans
  have g := XuGap.ActualU1PolaritySpectralU01.actual_wilson_norm_bound β U h
  norm_num
  linarith

theorem binom_inverse (h : gaugeDensity β U ≠ 0) :
    ∃ A : Op n, A * binMatrix (slack (wilsonH U)) = 1 ∧ ‖A‖ ≤ 1 := by
  let Z := slack (wilsonH U)
  let B := binMatrix Z
  have z : ‖Z‖ < 1 := (actual_slack_admitted β U h).trans_lt (by norm_num)
  have hz : star Z = Z := by
    unfold Z slack
    rw [star_sub,star_one,star_smul,star_pow,show star (wilsonH U) = wilsonH U from (actual_wilson_hermitian U).eq,
      show star (1/256:ℂ) = 1/256 by norm_num]
  have b : star B = B := binMatrix_selfadjoint Z z hz
  have t : B*B*(1-Z) = 1 := binMatrix_square_mul Z z
  refine ⟨B*(1-Z),Matrix.mul_eq_one_comm.mp (by rw [← mul_assoc]; exact t),?_⟩
  apply norm_from_square _ zero_le_one
  rw [pow_two,← CStarRing.norm_star_mul_self,star_mul,star_sub,star_one,hz,b,
    mul_assoc,← mul_assoc B B (1-Z),t,mul_one,one_pow]
  exact unscaled_square h

#print axioms LinkVolume.norm_from_square
#print axioms LinkVolume.unscaled_square
#print axioms LinkVolume.binom_inverse

end LinkVolume
end
