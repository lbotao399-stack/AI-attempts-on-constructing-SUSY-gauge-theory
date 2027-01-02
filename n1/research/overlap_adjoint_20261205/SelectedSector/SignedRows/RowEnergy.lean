import SignedRows.Anticommutator

/-! The two squared norms add to the exact identity for a single occurrence. Dropping the adjoint square gives a bound uniform in the length of the word. -/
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

theorem form_first_add (x y z : Ext) : form (x+y) z = form x z + form y z := by
  rw [← form_swap, form_add, map_add, form_swap, form_swap]

theorem row_adjoint (c : S → S → ℂ) (i : S) (x y : Ext) :
    form (applyRow c i x) y = form x (applyAdjoint c i y) := by
  rw [applyRow, applyAdjoint, form_first_add, form_add, create_erase, partner_adjoint]

theorem adjoint_row (c : S → S → ℂ) (i : S) (x y : Ext) :
    form (applyAdjoint c i x) y = form x (applyRow c i y) := by
  rw [← form_swap, ← row_adjoint, form_swap]

theorem row_energy (c : S → S → ℂ) (i : S) (v : Ext) :
    sizeSq (applyRow c i v) + sizeSq (applyAdjoint c i v) =
      (1+∑ j, ‖c i j‖^2) * sizeSq v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← form_self, ← form_self, row_adjoint, adjoint_row,
    ← form_add, car, form_smul, form_self, Complex.ofReal_mul]

theorem row_bound (c : S → S → ℂ) (i : S) (v : Ext) :
    sizeSq (applyRow c i v) ≤ (1+∑ j, ‖c i j‖^2) * sizeSq v := by
  rw [← row_energy]
  exact le_add_of_nonneg_right (sizeSq_nn _)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.form_first_add
#print axioms XuGap.SignedRows.row_adjoint
#print axioms XuGap.SignedRows.adjoint_row
#print axioms XuGap.SignedRows.row_energy
#print axioms XuGap.SignedRows.row_bound
