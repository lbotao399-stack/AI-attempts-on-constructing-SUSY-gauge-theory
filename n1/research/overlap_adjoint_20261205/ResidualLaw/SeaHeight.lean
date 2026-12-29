import ResidualLaw.SeaResolvent

/-! The full massive covariance on a singular space of the original
half-overlap. The identity holds on complete eigenspaces, including
the kernel and unit modes. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include h in
theorem sea_massive_normal (t : ℝ) :
    massive U t * star (massive U t) = star (massive U t) * massive U t := by
  simp only [massive,star_add,star_smul,star_one,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,actual_overlap_normal β U h]
  module

include h in
theorem sea_commute_star (t : ℝ) :
    (1-overlap U) * star (massive U t) = star (massive U t) * (1-overlap U) := by
  simp only [massive,star_add,star_smul,star_one,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,actual_overlap_normal β U h]
  module

include h hm hm1 in
theorem sea_K_weight :
    (star (sea_K U m) * sea_K U m) * (star (massive U m) * massive U m) =
      1 - star (overlap U) * overlap U := by
  rw [← sea_massive_normal β U h, mul_assoc (star (sea_K U m)),
    ← mul_assoc (sea_K U m),sea_K_right β U h hm hm1,sea_commute_star β U h,← mul_assoc,
    ← star_mul,sea_K_left β U h hm hm1,sea_complement β U h]

variable (x : Slot n → ℂ) {c : ℝ}
    (hx : (star (overlap U) * overlap U) *ᵥ x = (c:ℂ)^2 • x)

include h hx in
theorem sea_height (t : ℝ) :
    (star (massive U t) * massive U t) *ᵥ x =
      ((c^2 + t^2*(1-c^2) : ℝ):ℂ) • x := by
  rw [sea_normal β U h,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.sub_mulVec,
    Matrix.one_mulVec,hx]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  module

include hm in
theorem sea_height_pos (hc : c^2 ≤ 1) : 0 < c^2 + m^2*(1-c^2) := by
  rcases hc.eq_or_lt with h1|h1
  · rw [h1,sub_self,mul_zero,add_zero]
    exact zero_lt_one
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hm) (sub_pos.mpr h1))

include h hm hm1 hx in
theorem sea_K_height (hc : c^2 ≤ 1) :
    (star (sea_K U m) * sea_K U m) *ᵥ x =
      (((1-c^2)/(c^2 + m^2*(1-c^2)) : ℝ):ℂ) • x := by
  have b := congrArg (fun A : Op n => A *ᵥ x) (sea_K_weight β U h hm hm1)
  dsimp only at b
  rw [← Matrix.mulVec_mulVec,sea_height β U h x hx,Matrix.mulVec_smul,Matrix.sub_mulVec,
    Matrix.one_mulVec,hx] at b
  have hn : ((c^2 + m^2*(1-c^2) : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sea_height_pos hm hc).ne'
  apply smul_right_injective _ hn
  dsimp only
  rw [b,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ hn,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow,sub_smul,one_smul]

#print axioms XuGap.sea_massive_normal
#print axioms XuGap.sea_commute_star
#print axioms XuGap.sea_K_weight
#print axioms XuGap.sea_height
#print axioms XuGap.sea_height_pos
#print axioms XuGap.sea_K_height
end XuGap
