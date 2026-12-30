import SignedRows.Insertion
import SignedRows.CoefficientForm

/-! The coefficient of the inserted basis state is conjugate to that of deletion, even at the empty and full boundaries. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))
variable [Fintype S]

theorem form_empty_right (x : Ext) : form x 0 = 0 := by simp [form]
theorem form_empty_left (x : Ext) : form 0 x = 0 := by simp [form]

theorem create_erase_basis (i : S) (u v : Finset S) :
    form (create i (actualOutputBasis u)) (actualOutputBasis v) =
      form (actualOutputBasis u) (eraseAt i (actualOutputBasis v)) := by
  by_cases hv : i ∈ v
  · obtain ⟨z,hz,ez,fz,_⟩ := occupied i v hv
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    apply mul_left_cancel₀ hn
    rw [← form_smul _ (eraseAt i (actualOutputBasis v)), fz, form_basis]
    by_cases he : u = v.erase i
    · subst u
      rw [ez, form_first, form_basis, if_pos rfl, mul_one, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hz]
      norm_num
    · rw [if_neg he]
      by_cases hu : i ∈ u
      · rw [(occupied i u hu).choose_spec.2.2.2, form_empty_left, mul_zero]
      obtain ⟨w,_,hw⟩ := insertion i u hu
      have e : insert i u ≠ v := by
        intro eq
        apply he
        rw [← eq, Finset.erase_insert hu]
      rw [hw, form_first, form_basis, if_neg e, mul_zero, mul_zero]
  · rw [erase_missing i v hv, form_empty_right]
    by_cases hu : i ∈ u
    · rw [(occupied i u hu).choose_spec.2.2.2, form_empty_left]
    obtain ⟨w,_,hw⟩ := insertion i u hu
    have e : insert i u ≠ v := by intro eq; apply hv; rw [← eq]; simp
    rw [hw, form_first, form_basis, if_neg e, mul_zero]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.form_empty_right
#print axioms XuGap.SignedRows.form_empty_left
#print axioms XuGap.SignedRows.create_erase_basis
