import ResidualLaw.SeaHeight

/-! Exact grading of the two parts, in the native ordered basis. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_even (m : ℝ) := (1/2:ℂ) • (sea_K U m + star (sea_K U m))
def sea_odd (m : ℝ) := (1/2:ℂ) • (sea_K U m - star (sea_K U m))

theorem sea_sum (m : ℝ) : sea_K U m = sea_even U m + sea_odd U m := by
  unfold sea_even sea_odd
  module

include h hm hm1 in
theorem sea_K_chir : star (sea_K U m) * chir = chir * sea_K U m := by
  have h1 : star ((massive U m)⁻¹) * star (massive U m) = 1 := by
    rw [← star_mul,(sea_inverse_pair β U h hm hm1).2,star_one]
  have e : star (massive U m) * chir = chir * massive U m := by
    rw [massive_star β U h m,mul_assoc,actual_chir_sq,mul_one]
  have b : star (massive U m) * (star (sea_K U m) * chir) =
      star (massive U m) * (chir * sea_K U m) := by
    rw [← mul_assoc,← star_mul,sea_K_right β U h hm hm1,← mul_assoc,e,
      mul_assoc,sea_K_left β U h hm hm1,star_sub,star_one,actual_overlap_star β U h,
      sub_mul,one_mul,mul_assoc,actual_chir_sq,mul_one,mul_sub,mul_one]
  have t := congrArg (fun X => star ((massive U m)⁻¹) * X) b
  simpa only [← mul_assoc,h1,one_mul] using t

include h hm hm1 in
theorem sea_chir_K : sea_K U m * chir = chir * star (sea_K U m) := by
  have e := sea_K_chir β U h hm hm1
  calc
    _ = chir * (chir * sea_K U m) * chir := by rw [← mul_assoc,actual_chir_sq,one_mul]
    _ = _ := by rw [← e,mul_assoc chir,mul_assoc (star (sea_K U m)),actual_chir_sq,mul_one]

include h hm hm1 in
theorem sea_parity :
    chir * sea_even U m = sea_even U m * chir ∧
    chir * sea_odd U m = -(sea_odd U m * chir) := by
  simp only [sea_even,sea_odd,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,sub_mul,
    sea_chir_K β U h hm hm1,sea_K_chir β U h hm hm1]
  constructor <;> module

include h hm hm1 in
theorem sea_even_value :
    sea_even U m = (m:ℂ) • (star (sea_K U m) * sea_K U m) := by
  rw [sea_even,sea_hermitian β U h hm hm1,sea_K_normal β U h hm hm1]
  module

theorem sea_odd_star (s : ℝ) : star (sea_odd U s) = -sea_odd U s := by
  rw [sea_odd,star_smul,star_sub,star_star,show star (1/2:ℂ) = 1/2 by norm_num]
  module

include h hm hm1 in
theorem sea_chirality (x : Slot n → ℂ) (s : ℂ) (e : chir *ᵥ x = s • x) :
    chir *ᵥ (sea_even U m *ᵥ x) = s • (sea_even U m *ᵥ x) ∧
    chir *ᵥ (sea_odd U m *ᵥ x) = -s • (sea_odd U m *ᵥ x) := by
  obtain ⟨a,b⟩ := sea_parity β U h hm hm1
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec x chir (sea_odd U m),a,b,Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,e,Matrix.mulVec_smul,Matrix.mulVec_smul,neg_smul]
  exact ⟨rfl,rfl⟩

#print axioms XuGap.sea_even
#print axioms XuGap.sea_odd
#print axioms XuGap.sea_sum
#print axioms XuGap.sea_K_chir
#print axioms XuGap.sea_chir_K
#print axioms XuGap.sea_parity
#print axioms XuGap.sea_even_value
#print axioms XuGap.sea_odd_star
#print axioms XuGap.sea_chirality
end XuGap
