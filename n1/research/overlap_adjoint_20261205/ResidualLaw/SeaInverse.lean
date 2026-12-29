import ResidualLaw.SeaSquare

/-! The original massive inverse, its centered part and the sharp
uniform norm bound. No rank restriction on the massless overlap. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_K (m : ℝ) := (1 - overlap U) * (massive U m)⁻¹

theorem sea_massive_split (m : ℝ) :
    massive U m = 1 - ((1-m:ℝ):ℂ) • (1-overlap U) := by
  dsimp [massive]
  module

include h hm hm1 in
theorem sea_inverse_pair :
    (massive U m)⁻¹ * massive U m = 1 ∧ massive U m * (massive U m)⁻¹ = 1 := by
  let Z : Op n := ((1-m:ℝ):ℂ) • (1-overlap U)
  have hz : ‖Z‖ < 1 := by
    dsimp [Z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (overlap_complement_norm β U h)
      (sub_nonneg.mpr hm1)) ?_
    linarith
  have e : binMatrix Z * binMatrix Z * massive U m = 1 := by
    rw [sea_massive_split]
    exact binMatrix_square_mul Z hz
  rw [Matrix.inv_eq_left_inv e]
  exact ⟨e,Matrix.mul_eq_one_comm.mp e⟩

include h hm hm1 in
theorem sea_centered_inverse :
    (massive U m)⁻¹ = 1 + ((1-m:ℝ):ℂ) • sea_K U m := by
  have t := (sea_inverse_pair β U h hm hm1).2
  rw [sea_massive_split U m,sub_mul,one_mul,smul_mul_assoc,← sea_massive_split U m] at t
  exact sub_eq_iff_eq_add.mp t

include h hm hm1 in
theorem sea_K_right : sea_K U m * massive U m = 1 - overlap U := by
  rw [sea_K,mul_assoc,(sea_inverse_pair β U h hm hm1).1,mul_one]

include h hm hm1 in
theorem sea_K_left : massive U m * sea_K U m = 1 - overlap U := by
  have e : massive U m * (1-overlap U) = (1-overlap U) * massive U m := by
    rw [sea_massive_split,sub_mul,mul_sub (1-overlap U) 1,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one]
  rw [sea_K,← mul_assoc,e,mul_assoc,(sea_inverse_pair β U h hm hm1).2,mul_one]

include h hm hm1 in
theorem sea_inverse_bound :
    ‖(massive U m)⁻¹‖ ≤ 1/m ∧ ‖sea_K U m‖ ≤ 1/m := by
  have e : ‖sea_K U m‖ ≤ ‖(massive U m)⁻¹‖ := by
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_complement_norm β U h)
  have b := norm_add_le (1 : Op n) (((1-m:ℝ):ℂ) • sea_K U m)
  rw [← sea_centered_inverse β U h hm hm1,norm_one,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm1)] at b
  have t : ‖(massive U m)⁻¹‖ ≤ 1/m := by
    rw [le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hm1)]
  exact ⟨t,e.trans t⟩

#print axioms XuGap.sea_K
#print axioms XuGap.sea_massive_split
#print axioms XuGap.sea_inverse_pair
#print axioms XuGap.sea_centered_inverse
#print axioms XuGap.sea_K_right
#print axioms XuGap.sea_K_left
#print axioms XuGap.sea_inverse_bound
end XuGap
