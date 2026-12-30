import XuGap.WardContactFactor
import XuGap.WardContactSchur
import XuGap.PhysicalContact
import XuGap.PhysicalCongruence

/-!
# The blocked determinant in the original slot order
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
namespace XuGap.WardContact

variable {n k : ℕ} (f : Fin k → Slot n → ℂ)

theorem reorder_form (B : Op n) :
    Matrix.of (orderRows f) * orderedMatrix B * (Matrix.of (orderRows f))ᵀ =
      Matrix.of f * B * (Matrix.of f)ᵀ := by
  ext i j
  change (Matrix.of (orderRows f) * orderedMatrix B) i ⬝ᵥ orderRow (f j) =
    (Matrix.of f * B) i ⬝ᵥ f j
  rw [Matrix.mul_apply_eq_vecMul,Matrix.mul_apply_eq_vecMul]
  change (orderRow (f i) ᵥ* orderedMatrix B) ⬝ᵥ orderRow (f j) = _
  rw [← ordered_vec,ordered_dot]
  rfl

theorem reorder_inv (A : Op n) (ha : IsUnit A) :
    orderedMatrix A⁻¹ = (orderedMatrix A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← order_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp ha)]
  exact order_identity

variable [NeZero n] (U : Config n) (m : ℝ)

def augmented (f : Fin k → Slot n → ℂ) :=
  let F := Matrix.of (orderRows f)
  pad (kernel U m) (F * contactFactor U m) F

theorem physical_schur (ha : IsUnit (majoranaMatrix U m)) :
    (augmented U m f).det = (kernel U m).det *
      (Matrix.of f * ((majoranaMatrix U m)⁻¹ + charge) * (Matrix.of f)ᵀ).det := by
  rw [← reorder_form]
  have he : orderedMatrix ((majoranaMatrix U m)⁻¹ + charge) =
      (kernel U m)⁻¹ + WardGram.first n :=
    congrArg (· + orderedMatrix charge) (reorder_inv _ ha)
  rw [he]
  exact eliminate (kernel U m) (WardGram.first n) _ ((ordered_unit _).mpr ha)

#print axioms XuGap.WardContact.reorder_form
#print axioms XuGap.WardContact.reorder_inv
#print axioms XuGap.WardContact.augmented
#print axioms XuGap.WardContact.physical_schur

end XuGap.WardContact
