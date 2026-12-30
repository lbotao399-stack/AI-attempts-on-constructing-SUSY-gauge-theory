import PairedHeatKetError
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential

/-! Sharper whole-ket bound from the product of all independently paired
excitations. Unlike 2^p e^-u, this keeps the combinatorial mismatch cost
in the exponent of each changed pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Step18Aux.Heat
open ActualHeatPairCoefficient432
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

def factor (lam : J→ℝ) (u:ℝ) (j:J) (b:Bool) : ℝ :=
  if b=positivePattern lam j then 1 else Real.exp (-2*u*|lam j|)

theorem coefficient_prod (lam:J→ℝ) (u:ℝ) (o:Pattern J) :
    Real.exp (-u*mismatch lam o)=∏ j,factor lam u j (o j) := by
  unfold mismatch
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  unfold factor positivePattern
  split_ifs
  · simp
  · congr 1; ring

theorem factor_bool_sum (lam:J→ℝ) (u:ℝ) (j:J) :
    ∑ b:Bool,factor lam u j b=1+Real.exp (-2*u*|lam j|) := by
  rw [Fintype.sum_bool]
  unfold factor
  cases h:positivePattern lam j <;> simp [add_comm]

theorem all_coefficients_product (lam:J→ℝ) (u:ℝ) :
    ∑ o:Pattern J,Real.exp (-u*mismatch lam o) =
      ∏ j,(1+Real.exp (-2*u*|lam j|)) := by
  simp_rw [coefficient_prod]
  rw [←Fintype.prod_sum]
  exact Finset.prod_congr rfl (fun j _=>factor_bool_sum lam u j)

theorem coordinate_error_eq (lam:J→ℝ) (u:ℝ) (o:Pattern J) :
    ‖(extractedHeat lam u-occupiedKet lam) o‖ =
      Real.exp (-u*mismatch lam o) - (if o=positivePattern lam then 1 else 0) := by
  classical
  change ‖extractedHeat lam u o-occupiedKet lam o‖=_
  by_cases ho:o=positivePattern lam
  · subst o
    simp [positive_mismatch_zero]
  · rw [extractedHeat_apply,occupiedKet_apply,if_neg ho,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),if_neg ho,sub_zero]

theorem coordinate_error_prod (lam:J→ℝ) (u:ℝ) :
    ∑ o:Pattern J,‖(extractedHeat lam u-occupiedKet lam) o‖ =
      (∏ j,(1+Real.exp (-2*u*|lam j|)))-1 := by
  classical
  simp_rw [coordinate_error_eq]
  rw [Finset.sum_sub_distrib,all_coefficients_product]
  simp

theorem paired_ket_product_error (lam:J→ℝ) (u:ℝ) :
    ‖extractedHeat lam u-occupiedKet lam‖ ≤
      (∏ j,(1+Real.exp (-2*u*|lam j|)))-1 := by
  rw [←coordinate_error_prod]
  exact ket_norm_le_coordinate_sum _

theorem uniform_paired_product_error (lam:J→ℝ) {u γ:ℝ} (hu:0≤u)
    (hg:∀ j,γ≤|lam j|) :
    ‖extractedHeat lam u-occupiedKet lam‖ ≤
      (1+Real.exp (-2*u*γ))^(Fintype.card J)-1 := by
  apply (paired_ket_product_error lam u).trans
  apply sub_le_sub_right
  calc
    _ ≤ ∏ _j:J, (1+Real.exp (-2*u*γ)) := by
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _
        apply add_le_add_right
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (hg i) (by linarith)
    _ = _ := by simp

theorem exponential_paired_error (lam:J→ℝ) {u γ:ℝ} (hu:0≤u)
    (hg:∀ j,γ≤|lam j|) :
    ‖extractedHeat lam u-occupiedKet lam‖ ≤
      Real.exp (Fintype.card J*Real.exp (-2*u*γ))-1 := by
  apply (uniform_paired_product_error lam hu hg).trans
  apply sub_le_sub_right
  have h : 1+Real.exp (-2*u*γ)≤Real.exp (Real.exp (-2*u*γ)) :=
    by simpa [add_comm] using Real.add_one_le_exp (Real.exp (-2*u*γ))
  calc
    _ ≤ (Real.exp (Real.exp (-2*u*γ)))^(Fintype.card J) := by gcongr
    _ = _ := by rw [←Real.exp_nat_mul]

#print axioms coefficient_prod
#print axioms all_coefficients_product
#print axioms coordinate_error_prod
#print axioms paired_ket_product_error
#print axioms uniform_paired_product_error
#print axioms exponential_paired_error
end Step18Aux.Heat
