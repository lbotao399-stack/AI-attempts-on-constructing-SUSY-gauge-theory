import ResidualLaw.SeaOpposite
import XuGap.PhysicalResolution

/-! Work with the original full projections of the massless Gram.
Every nonnegative squared height is allowed, including the zero height. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include h in
theorem sea_project_mass (s t : ℝ) : atom U s * massive U t = massive U t * atom U s := by
  simp only [massive,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,atom_overlap h]

include h hm hm1 in
theorem sea_project_K (s : ℝ) : atom U s * sea_K U m = sea_K U m * atom U s := by
  have eq : atom U s * sea_K U m * massive U m = sea_K U m * atom U s * massive U m := by
    rw [mul_assoc,sea_K_right β U h hm hm1,mul_assoc,sea_project_mass β U h,
      ← mul_assoc (sea_K U m),sea_K_right β U h hm hm1,mul_sub,sub_mul,mul_one,one_mul,atom_overlap h]
  have he := congrArg (fun A => A * (massive U m)⁻¹) eq
  simpa only [mul_assoc,(sea_inverse_pair β U h hm hm1).2,mul_one] using he

include hm hm1 in
theorem sea_height_lower {s : ℝ} (hs : 0 ≤ s) :
    0 < m^2 ∧ m^2 ≤ s + m^2*(1-s) := by
  refine ⟨sq_pos_of_pos hm,?_⟩
  have z : m^2 ≤ 1 := by simpa using pow_le_pow_left₀ hm.le hm1 2
  nlinarith [mul_nonneg hs (sub_nonneg.mpr z)]

include h hm hm1 in
theorem sea_project_gram {s : ℝ} (hs : 0 ≤ s) :
    (star (sea_K U m) * sea_K U m) * atom U s =
      (((1-s)/(s + m^2*(1-s)):ℝ):ℂ) • atom U s := by
  have ha : (star (massive U m) * massive U m) * atom U s =
      ((s + m^2*(1-s):ℝ):ℂ) • atom U s := by
    rw [sea_normal β U h,singular_left h,add_mul,smul_mul_assoc,sub_mul,one_mul,
      (atom_fibre h s).right,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_one]
    module
  have e := congrArg (fun A => A * atom U s) (sea_K_weight β U h hm hm1)
  dsimp only at e
  rw [mul_assoc,ha,mul_smul_comm,singular_left h,sub_mul,one_mul,(atom_fibre h s).right] at e
  obtain ⟨hp,hq⟩ := sea_height_lower hm hm1 hs
  have hn : ((s + m^2*(1-s):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp.trans_le hq).ne'
  apply smul_right_injective _ hn
  dsimp only
  rw [e,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ hn,Complex.ofReal_sub,
    Complex.ofReal_one,sub_smul,one_smul]

include h hm hm1 in
theorem sea_project_two {s t : ℝ} (e : s ≠ t) :
    atom U s * sea_K U m * atom U t = 0 := by
  rw [sea_project_K β U h hm hm1,mul_assoc,(atom_fibre h s).disjoint (atom_fibre h t) e,mul_zero]

#print axioms XuGap.sea_project_mass
#print axioms XuGap.sea_project_K
#print axioms XuGap.sea_height_lower
#print axioms XuGap.sea_project_gram
#print axioms XuGap.sea_project_two
end XuGap
