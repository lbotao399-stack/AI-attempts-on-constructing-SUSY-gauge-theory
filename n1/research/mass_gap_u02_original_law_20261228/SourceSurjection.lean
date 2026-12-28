import XuGap.SourceLinearity
import XuGap.SourceOrder
import Mathlib.Data.Matrix.Rank

/-!
# A nonzero top coefficient requires an independent ordered family

The alternating map is complex multilinear in the rows. Its construction
does not need invertibility of the quadratic form.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I K P : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Fintype P]

def alternatingSource [DecidableEq K] [DecidableEq P] (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) :
    (I → ℂ) [⋀^K]→ₗ[ℂ] ℂ where
  toFun B := sourceTop e A (Matrix.of B)
  map_update_add' := by
    intro d B k v w
    exact sourceTop_add_row e A (Matrix.of B) k v w
  map_update_smul' := by
    intro d B k c v
    exact sourceTop_smul_row e A (Matrix.of B) k c v
  map_eq_zero_of_eq' B i j he h := sourceTop_repeat e A (Matrix.of B) h he

omit [DecidableEq I] in
theorem independentRows_surjective (B : Matrix K I ℂ) (h : LinearIndependent ℂ B.row) :
    Function.Surjective B.mulVec := by
  have hr : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi]
    exact h.rank_matrix
  exact LinearMap.range_eq_top.mp hr

theorem sourceTop_surjective [DecidableEq K] [DecidableEq P] (e : (K ⊕ Paired P) ≃ I)
    (A : CBlock I) (B : Matrix K I ℂ) (h : sourceTop e A B ≠ 0) :
    Function.Surjective B.mulVec := by
  apply independentRows_surjective
  by_contra he
  exact h ((alternatingSource e A).map_linearDependent B.row he)

end XuGap

#print axioms XuGap.independentRows_surjective
#print axioms XuGap.sourceTop_surjective
