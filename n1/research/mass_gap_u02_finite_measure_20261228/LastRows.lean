import XuGap.KernelRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Linear replacement of the last two source rows
-/

open Function
variable {N k : ℕ} (f : Rows N k)

theorem replace_next (u v x : Row N) :
    update (appendRows f u v) (Fin.natAdd k 0) x = appendRows f x v := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    have h : Fin.castAdd 2 i ≠ Fin.natAdd k 0 := by
      intro e
      have t := congrArg Fin.val e
      change i.val = k + (0:Fin 2).val at t
      omega
    rw [update_of_ne h,append_left,append_left]
  · intro i
    fin_cases i <;> simp [update_apply,append_right,Fin.natAdd_inj]

theorem replace_last (u v x : Row N) :
    update (appendRows f u v) (Fin.natAdd k 1) x = appendRows f u x := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    have h : Fin.castAdd 2 i ≠ Fin.natAdd k 1 := by
      intro e
      have t := congrArg Fin.val e
      change i.val = k + (1:Fin 2).val at t
      omega
    rw [update_of_ne h,append_left,append_left]
  · intro i
    fin_cases i <;> simp [update_apply,append_right,Fin.natAdd_inj]

variable [NeZero N] (A : Kernel N)

def nextFunctional {N k : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k) (v : Row N) :
    Row N →ₗ[ℂ] ℂ :=
  (linearWord A (k+2)).toLinearMap (appendRows f 0 v) (Fin.natAdd k 0)

def lastFunctional {N k : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k) (u : Row N) :
    Row N →ₗ[ℂ] ℂ :=
  (linearWord A (k+2)).toLinearMap (appendRows f u 0) (Fin.natAdd k 1)

theorem apply_next (u v : Row N) :
    nextFunctional A f v u = orderedWord N (k+2) A (appendRows f u v) := by
  rw [nextFunctional,MultilinearMap.toLinearMap_apply,replace_next,linearWord_apply]

theorem apply_last (u v : Row N) :
    lastFunctional A f u v = orderedWord N (k+2) A (appendRows f u v) := by
  rw [lastFunctional,MultilinearMap.toLinearMap_apply,replace_last,linearWord_apply]

#print axioms XuGap.OriginalMeasure.replace_next
#print axioms XuGap.OriginalMeasure.replace_last
#print axioms XuGap.OriginalMeasure.apply_next
#print axioms XuGap.OriginalMeasure.apply_last

end XuGap.OriginalMeasure
