import MassPair.Forms

/-! After dividing on the right by the massive matrix, the two squared norms at zero and twice the squared mass add to twice the identity. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m

def deficit := 1 - star (D*K) * (D*K)

include g in
theorem gram :
    star M * M = star D * D + ((m^2:ℝ):ℂ) • (star (1-D) * (1-D)) := by
  rw [RelativeWord.line]
  simp only [star_add,star_smul,star_sub,star_one,show star (m:ℂ)=(m:ℂ) from
    Complex.conj_ofReal _,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,sub_mul,
    mul_one,one_mul]
  rw [actual_overlap_circle β U g]
  module

include g hm u in
theorem sum_rule :
    star (D*K)*(D*K) +
      ((m^2:ℝ):ℂ) • (star ((1-D)*K) * ((1-D)*K)) = 1 := by
  have e := mul_eq_one_comm.mp (inverse β U g m hm u)
  calc
    _ = star (M*K)*(M*K) := by
      rw [star_mul M,← mul_assoc (star K * star M) M K, mul_assoc (star K) (star M),gram β U g]
      simp only [star_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
    _ = 1 := by rw [e,star_one,one_mul]

include g hm u in
theorem quadratic :
    deficit U m = ((m^2:ℝ):ℂ) • (star ((1-D)*K) * ((1-D)*K)) := by
  exact sub_eq_of_eq_add' (sum_rule β U g m hm u).symm

include g hm u twice in
theorem doubled :
    star (N*K)*(N*K) = 1 + deficit U m := by
  have d := sum_rule β U g m hm u
  rw [star_mul,← mul_assoc,mul_assoc (star K) (star N),gram β U g v,twice]
  rw [quadratic β U g m hm u]
  conv => rhs; lhs; rw [← d]
  simp only [star_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  module

end

/-! The Gram defect of the compensated kinetic matrix is the square of the original defect, with no massless inversion. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m

def filtered := D*K*(N*K)

theorem symmetric : star X = X := by
  unfold deficit
  rw [star_sub,star_one,star_mul,star_star]

theorem hermitian : (X).IsHermitian := symmetric U m

include g hm u in
theorem low_cost : ‖K‖ ≤ m⁻¹ := by
  have a := RelativeWord.cost β U g m hm u
  change ‖root U m‖ ≤ _ at a
  rw [green]
  refine (norm_mul_le _ _).trans ((mul_self_le_mul_self (norm_nonneg _) a).trans_eq ?_)
  rw [← pow_two,inv_pow,Real.sq_sqrt hm.le]

include g hm u in
theorem defect_norm : ‖X‖ ≤ 1 := by
  rw [quadratic β U g m hm u,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),CStarRing.norm_star_mul_self]
  have a := (norm_mul_le (1-D) K).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (overlap_complement_norm β U g)).trans (low_cost β U g m hm u))
  refine (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) a)
    (sq_nonneg m)).trans_eq ?_
  rw [← pow_two,← mul_pow,mul_inv_cancel₀ hm.ne',one_pow]

include g hm u twice in
theorem fourth :
    star (filtered U m v) * filtered U m v = 1 - X^2 := by
  have a := product U (dirac β U g) (green_form β U g m hm u)
  have b := product U (massive_form β U g v) (green_form β U g m hm u)
  have e : Commute (star (N*K)) (star (D*K)*(D*K)) :=
    ((commute U b a).star_star).mul_right (adjoint β U g b a)
  have d : star (D*K)*(D*K) = 1-X := by simp [deficit]
  rw [filtered,star_mul,mul_assoc,← mul_assoc (star (D*K)),← mul_assoc,e.eq,mul_assoc,
      doubled β U g m hm u v twice,d]
  noncomm_ring

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.deficit
#print axioms XuGap.MassPair.gram
#print axioms XuGap.MassPair.sum_rule
#print axioms XuGap.MassPair.quadratic
#print axioms XuGap.MassPair.doubled
#print axioms XuGap.MassPair.filtered
#print axioms XuGap.MassPair.symmetric
#print axioms XuGap.MassPair.hermitian
#print axioms XuGap.MassPair.low_cost
#print axioms XuGap.MassPair.defect_norm
#print axioms XuGap.MassPair.fourth
