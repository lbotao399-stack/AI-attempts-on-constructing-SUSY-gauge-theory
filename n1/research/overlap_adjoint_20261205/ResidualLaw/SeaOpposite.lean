import ResidualLaw.SeaChiral
import Mathlib.Tactic.FieldSimp

/-! Opposite Weyl height and exact kernel cancellation in the divided
matrix. No massless divided source coefficients are used. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include h hm hm1 in
theorem sea_odd_square :
    star (sea_odd U m) * sea_odd U m =
    star (sea_K U m) * sea_K U m - (m:ℂ)^2 •
      ((star (sea_K U m) * sea_K U m) * (star (sea_K U m) * sea_K U m)) := by
  have e : star (sea_odd U m) * sea_odd U m + sea_even U m * sea_even U m =
      star (sea_K U m) * sea_K U m := by
    rw [sea_odd_star]
    simp only [sea_odd,sea_even,neg_mul,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,
      mul_sub,sea_K_normal β U h hm hm1]
    module
  rw [sea_even_value β U h hm hm1,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two] at e
  exact eq_sub_of_add_eq e

variable (x : Slot n → ℂ) {c : ℝ}
    (hx : (star (overlap U) * overlap U) *ᵥ x = (c:ℂ)^2 • x)

include h hm hm1 hx in
theorem sea_odd_height (hc : c^2 ≤ 1) :
    (star (sea_odd U m) * sea_odd U m) *ᵥ x =
      ((c^2*(1-c^2)/(c^2 + m^2*(1-c^2))^2 : ℝ):ℂ) • x := by
  have e := sea_K_height β U h hm hm1 x hx hc
  let q := (1-c^2)/(c^2 + m^2*(1-c^2))
  have ht : q - m^2 * (q*q) = c^2*(1-c^2)/(c^2 + m^2*(1-c^2))^2 := by
    have hn := (sea_height_pos hm hc).ne'
    dsimp only [q]
    field_simp
    ring
  rw [sea_odd_square β U h hm hm1,Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,
    ← Matrix.mulVec_mulVec x (star (sea_K U m) * sea_K U m),e,Matrix.mulVec_smul,e,
    smul_smul,smul_smul,← sub_smul,← ht]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,q,mul_assoc]

include h hm hm1 in
theorem sea_zero_mode (zero : overlap U *ᵥ x = 0) :
    sea_odd U m *ᵥ x = 0 ∧ sea_K U m *ᵥ x = (m:ℂ)⁻¹ • x := by
  have hx0 : (star (overlap U) * overlap U) *ᵥ x = ((0:ℝ):ℂ)^2 • x := by
    rw [← Matrix.mulVec_mulVec,zero]
    simp
  have a := sea_odd_height β U h hm hm1 x hx0 (by norm_num)
  have b := congrArg (fun A : Op n => A *ᵥ x) (sea_K_right β U h hm hm1)
  dsimp only at b
  rw [← Matrix.mulVec_mulVec,massive,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc,Matrix.one_mulVec,zero,smul_zero,add_zero,
    Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.one_mulVec,zero,sub_zero] at b
  refine ⟨(Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp ?_,?_⟩
  · simpa using a
  · exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr hm.ne')).mpr b

include h hm hm1 in
theorem sea_unit_mode (unit : (star (overlap U) * overlap U) *ᵥ x = x) :
    sea_K U m *ᵥ x = 0 ∧ sea_odd U m *ᵥ x = 0 := by
  have e : (star (overlap U) * overlap U) *ᵥ x = ((1:ℝ):ℂ)^2 • x := by simpa using unit
  constructor
  · apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp
    simpa using sea_K_height β U h hm hm1 x e (by norm_num)
  · apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp
    simpa using sea_odd_height β U h hm hm1 x e (by norm_num)

#print axioms XuGap.sea_odd_square
#print axioms XuGap.sea_odd_height
#print axioms XuGap.sea_zero_mode
#print axioms XuGap.sea_unit_mode
end XuGap
