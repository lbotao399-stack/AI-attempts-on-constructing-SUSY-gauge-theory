import Su2Fine.Lift

/-! An explicit lower bound on all column lengths implies two-sided invertibility and uniform inverse bounds in the Euclidean operator norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem len_zero_iff (v : Test I) : len v = 0 ↔ v = 0 := by
  change ‖(EuclideanSpace.equiv I ℂ).symm v‖ = 0 ↔ _
  rw [norm_eq_zero,map_eq_zero_iff _ (EuclideanSpace.equiv I ℂ).symm.injective]

theorem op_bound (A : Matrix I I ℂ) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ v : Test I, len (A *ᵥ v) ≤ K * len v) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro v
  exact hb (fun i => v i)

theorem inverse_bound (A : Matrix I I ℂ) {K : ℝ} (hk : 0 < K)
    (h : ∀ v : Test I, len v ≤ K * len (A *ᵥ v)) :
    IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ K ∧ ‖(star A)⁻¹‖ ≤ K := by
  have ha : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    have hv := h (x-y)
    rw [Matrix.mulVec_sub,he,sub_self,(len_zero_iff _).mpr rfl,mul_zero] at hv
    exact sub_eq_zero.mp ((len_zero_iff _).mp (le_antisymm hv (len_nonneg _)))
  have hi : ‖A⁻¹‖ ≤ K := by
    apply op_bound _ hk.le
    intro v
    have hb := h (A⁻¹ *ᵥ v)
    rwa [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      Matrix.one_mulVec] at hb
  refine ⟨ha,ha.star,hi,?_⟩
  rw [Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_nonsing_inv,
    Matrix.l2_opNorm_conjTranspose]
  exact hi

omit [DecidableEq I] in
theorem form_to_length (A : Matrix I I ℂ) {K : ℝ} (hk : 0 < K)
    (h : ∀ v, len v ^ 2 ≤ K * form A v) (v : Test I) :
    len v ≤ K * len (A *ᵥ v) := by
  by_cases hv : v = 0
  · rw [hv,Matrix.mulVec_zero,(len_zero_iff _).mpr rfl,mul_zero]
  have hp := (len_nonneg v).lt_of_ne (Ne.symm (mt (len_zero_iff v).mp hv))
  apply le_of_mul_le_mul_left _ hp
  rw [← sq,mul_left_comm]
  exact (h v).trans (mul_le_mul_of_nonneg_left (form_upper _ _) hk.le)

end XuGap.Su2Construction.Fine
end
