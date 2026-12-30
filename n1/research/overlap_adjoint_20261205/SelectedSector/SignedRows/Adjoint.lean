import SignedRows.BasisAdjoint

/-! Extend the coordinate identity to all states in the finite occurrence space. -/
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

theorem form_first_sum {I : Type} [Fintype I] (f : I → Ext) (x : Ext) :
    form (∑ i, f i) x = ∑ i, form (f i) x := by
  rw [← form_swap, form_sum, map_sum]
  simp only [form_swap]

omit [Fintype S] in
theorem create_sum {I : Type} [Fintype I] (i : S) (f : I → Ext) :
    create i (∑ j, f j) = ∑ j, create i (f j) := by
  simp only [create, Finset.mul_sum]

omit [Fintype S] in
theorem create_smul (i : S) (a : ℂ) (x : Ext) : create i (a • x) = a • create i x :=
  mul_smul_comm _ _ _

theorem create_erase (i : S) (x y : Ext) :
    form (create i x) y = form x (eraseAt i y) := by
  have aux (u : Finset S) :
      form (create i (actualOutputBasis u)) y = form (actualOutputBasis u) (eraseAt i y) := by
    rw [← (actualOutputBasis (O := S)).sum_repr y, form_sum, map_sum, form_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, form_smul, form_smul, create_erase_basis]
  rw [← (actualOutputBasis (O := S)).sum_repr x, create_sum, form_first_sum, form_first_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [create_smul, form_first, form_first, aux]

theorem erase_adjoint (i : S) (x y : Ext) : form (eraseAt i x) y = form x (create i y) := by
  rw [← form_swap, ← create_erase, form_swap]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.form_first_sum
#print axioms XuGap.SignedRows.create_sum
#print axioms XuGap.SignedRows.create_smul
#print axioms XuGap.SignedRows.create_erase
#print axioms XuGap.SignedRows.erase_adjoint
