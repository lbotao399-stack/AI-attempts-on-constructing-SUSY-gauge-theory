import XuGap.WardContactShear
import XuGap.WardContactPhysical

/-!
# From the Pfaffian ordering to the true unordered slot space

Apply the very same slot permutation on both sides of the square.
No sign of a Pfaffian is chosen upon reindexing.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
namespace XuGap.WardContact

variable {n k : ℕ} (f : Fin k → Slot n → ℂ)

theorem ordered_antisymmetric (A C : Op n) :
    (antisymmetric (orderedMatrix A) (orderedMatrix C) (Matrix.of (orderRows f))).det =
      (antisymmetric A C (Matrix.of f)).det := by
  let e := Equiv.sumCongr (slotOrder n).symm (Equiv.refl (Fin k))
  rw [← Matrix.det_submatrix_equiv_self e (antisymmetric A C (Matrix.of f))]
  unfold antisymmetric
  rw [reorder_form]
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

variable [NeZero n] (U : Config n) (m : ℝ)

theorem auxiliary_det :
    (augmented U m f).det = (antisymmetric (majoranaMatrix U m) charge (Matrix.of f)).det := by
  rw [← ordered_antisymmetric, shear_det]
  rfl

#print axioms XuGap.WardContact.ordered_antisymmetric
#print axioms XuGap.WardContact.auxiliary_det

end XuGap.WardContact
