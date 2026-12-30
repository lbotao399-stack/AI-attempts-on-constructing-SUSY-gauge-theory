import XuGap.WardContactDouble

/-!
# Transporting a bilinear pairing through the ordered slots
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardContact

variable {I : Type} [Fintype I] {N : ℕ} (e : I ≃ Fin N)

def order (v : I → ℂ) : Row N := v ∘ e.symm

def arrange (A : Matrix I I ℂ) : Kernel N := Matrix.reindex e e A

theorem arrange_pair (A : Matrix I I ℂ) (u v : I → ℂ) :
    order e u ⬝ᵥ (order e v ᵥ* arrange e A) = u ⬝ᵥ (v ᵥ* A) := by
  simp only [dotProduct,Matrix.vecMul,order,Function.comp_apply,arrange,Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

omit [Fintype I] in
theorem arrange_skew (A : Matrix I I ℂ) (h : Aᵀ = -A) : Skew (arrange e A) := by
  intro i j
  exact congrFun (congrFun h (e.symm i)) (e.symm j)

theorem arrange_unit [DecidableEq I] (A : Matrix I I ℂ) (h : IsUnit A) :
    IsUnit (arrange e A) :=
  h.map (Matrix.reindexAlgEquiv ℂ ℂ e)

#print axioms XuGap.WardContact.order
#print axioms XuGap.WardContact.arrange
#print axioms XuGap.WardContact.arrange_pair
#print axioms XuGap.WardContact.arrange_skew
#print axioms XuGap.WardContact.arrange_unit

end XuGap.WardContact
