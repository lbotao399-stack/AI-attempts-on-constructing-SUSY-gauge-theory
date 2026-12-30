import XuGap.WardDefectNull
import XuGap.WardGramPad
import XuGap.WardContactFactor
import XuGap.PhysicalCongruence

/-!
# The massless bulk with the true mass-dependent contact border
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
open XuGap.WardContact
namespace XuGap.WardDefect

variable {n k : ℕ} (f : Fin k → Slot n → ℂ)

theorem unordered (M B : Op n) :
    missing (pad (orderedMatrix M)
      (Matrix.of (orderRows f) * orderedMatrix B) (Matrix.of (orderRows f))) =
    missing (pad M (Matrix.of f * B) (Matrix.of f)) := by
  let e := Equiv.sumCongr (slotOrder n).symm (Equiv.refl (Fin k))
  have h : pad (orderedMatrix M)
      (Matrix.of (orderRows f) * orderedMatrix B) (Matrix.of (orderRows f)) =
      (pad M (Matrix.of f * B) (Matrix.of f)).submatrix e e := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rfl
    · change (Matrix.of (orderRows f) * orderedMatrix B) i j =
        (Matrix.of f * B) i ((slotOrder n).symm j)
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul]
      exact (congrFun (ordered_vec (f i) B) j).symm
    · rfl
  rw [missing,h,Matrix.rank_submatrix,Fintype.card_congr e]
  rfl

variable [NeZero n] (U : Config n) (m : ℝ)

def defect (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ) :=
  missing (pad (kernel U 0) (Matrix.of (orderRows f) * contactFactor U m)
    (Matrix.of (orderRows f)))

theorem correction : contactFactor U m = orderedMatrix (massive U m - 1) := by
  have h : charge (n := n) * charge = -1 := by
    have he := charge_inverse (n := n)
    rw [neg_mul] at he
    exact neg_eq_iff_eq_neg.mp he
  rw [contactFactor,WardGram.first,kernel,majoranaMatrix,← order_mul,← Matrix.mul_assoc,h,
    Matrix.neg_mul,Matrix.one_mul]
  change -(1 + -orderedMatrix (massive U m)) =
    orderedMatrix (massive U m) - orderedMatrix (1 : Op n)
  rw [order_identity,← sub_eq_add_neg,neg_sub]

theorem defect_eq :
    defect U m f = missing (pad (charge * overlap U)
      (Matrix.of f * (massive U m - 1)) (Matrix.of f)) := by
  have hz : kernel U 0 = orderedMatrix (charge * overlap U) := by
    change orderedMatrix (charge * massive U masslessTuning) = _
    rw [massive_zero]
  rw [defect,hz,correction,unordered]

#print axioms XuGap.WardDefect.unordered
#print axioms XuGap.WardDefect.defect
#print axioms XuGap.WardDefect.correction
#print axioms XuGap.WardDefect.defect_eq

end XuGap.WardDefect
