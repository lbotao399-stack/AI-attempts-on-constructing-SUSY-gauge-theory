import ResidualLaw.SeaLine
import XuGap.SharpPair

/-! Total variation at the original squared heights, including the full
zero space. The two rows can be chosen on the same gauge configuration. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate

omit [NeZero n] in
theorem sea_charge_length (x : Test (Slot n)) :
    rowLength ((-charge) *ᵥ x) = rowLength x := by
  rw [← Matrix.vecMul_transpose,Matrix.transpose_neg,charge_transpose,neg_neg]
  unfold rowLength
  congr 1
  apply Complex.ofReal_injective
  rw [row_gram,charge_adjoint,charge_right_inverse,Matrix.vecMul_one,rowPower_inner]

include h hm hm1 in
theorem sea_row_real (x : Test (Slot n)) :
    (rowMetric (x ᵥ* sea_K U m) x).re = m * rowPower (x ᵥ* sea_K U m) := by
  have e := congrArg (fun A : Op n => rowMetric (x ᵥ* A) x) (sea_hermitian β U h hm hm1)
  dsimp only at e
  have a (u v : Test (Slot n)) : rowMetric (u + v) x = rowMetric u x + rowMetric v x :=
    add_dotProduct _ _ _
  rw [Matrix.vecMul_add,a,← row_transport,← rowMetric_flip (x ᵥ* sea_K U m) x,
    row_scale_right,rowMetric_smul,← row_gram,← show ((2:ℝ):ℂ) = 2 by norm_num,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at e
  have d := congrArg Complex.re e
  rw [Complex.add_re,Complex.conj_re,Complex.ofReal_re] at d
  linarith

include h hm hm1 in
theorem sea_row_bound (x : Test (Slot n)) :
    rowLength (x ᵥ* sea_K U m) ≤ rowLength x / m := by
  have d := (Complex.re_le_norm _).trans (row_inner_bound (x ᵥ* sea_K U m) x)
  rw [sea_row_real β U h hm hm1,← rowLength_sq,pow_two,← mul_assoc,mul_comm m,
    mul_comm _ (rowLength x)] at d
  rw [le_div_iff₀ hm]
  rcases (rowLength_nn (x ᵥ* sea_K U m)).eq_or_lt with t|t
  · rw [← t,zero_mul]
    exact rowLength_nn _
  · exact le_of_mul_le_mul_right d t

def sea_at (m s : ℝ) (x y : Test (Slot n)) : ℂ :=
  (x ᵥ* (atom U s * sea_K U m * (-charge))) ⬝ᵥ y

include h hm hm1 in
theorem sea_variation (S : Finset ℝ) (x y : Test (Slot n)) :
    ∑ s ∈ S, ‖sea_at U m s x y‖ ≤ rowLength (x ᵥ* sea_K U m) * rowLength y := by
  have e := spectral_variation h S (x ᵥ* sea_K U m) ((-charge) *ᵥ y)
  rw [sea_charge_length] at e
  simpa only [sea_at,sea_project_K β U h hm hm1,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul] using e

include h hm hm1 in
theorem sea_variation_uniform (S : Finset ℝ) (x y : Test (Slot n)) :
    ∑ s ∈ S, ‖sea_at U m s x y‖ ≤ rowLength x * rowLength y / m := by
  refine (sea_variation β U h hm hm1 S x y).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (sea_row_bound β U h hm hm1 x) (rowLength_nn _)

#print axioms XuGap.sea_charge_length
#print axioms XuGap.sea_row_real
#print axioms XuGap.sea_row_bound
#print axioms XuGap.sea_at
#print axioms XuGap.sea_variation
#print axioms XuGap.sea_variation_uniform
end XuGap
