import XuGap.RealStructure

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The real adjoint representation and the four-spin symplectic matrix
-/

open Equiv

def spinFlip : Equiv.Perm (Fin 4) where
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def spinSign : Fin 4 → ℂ := ![1,-1,1,-1]

def spinSwap : SpinSwap (Fin 4) where
  flip := spinFlip
  coeff := spinSign
  twice := by intro i; fin_cases i <;> rfl
  opposite := by
    intro i
    fin_cases i <;> norm_num [spinSign,spinFlip] <;> rfl
  square := by intro i; fin_cases i <;> norm_num [spinSign]
  real := by intro i; fin_cases i <;> simp [spinSign]

theorem spin_entry (a b : Fin 4) :
    spinJ a b = if spinSwap.flip a = b then spinSwap.coeff a else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem real_gamma (μ : Fin 4) : spinSwap.fixed (gammaSpin μ) := by
  intro i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinSwap,spinSign,spinFlip,gammaSpin] <;>
    simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num

theorem real_grading : spinSwap.fixed gradingSpin := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinSwap,spinSign,spinFlip,gradingSpin] <;>
    simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero]

variable {n : ℕ}

def slotSwap (n : ℕ) : SpinSwap (Slot n) where
  flip := prodCongr (Equiv.refl _) (prodCongr spinSwap.flip (Equiv.refl _))
  coeff i := spinSwap.coeff i.2.1
  twice i := by
    change (i.1,spinSwap.flip (spinSwap.flip i.2.1),i.2.2) = _
    rw [spinSwap.twice]
  opposite i := spinSwap.opposite _
  square i := spinSwap.square _
  real i := spinSwap.real _

theorem slot_entry (i j : Slot n) :
    liftSpin spinJ i j = if (slotSwap n).flip i = j then (slotSwap n).coeff i else 0 := by
  simp only [liftSpin,spin_entry,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply,
    Prod.ext_iff]
  split_ifs <;> first | rfl | tauto

theorem left_J (M : Op n) (i j : Slot n) :
    (liftSpin (n := n) spinJ * M) i j = (slotSwap n).coeff i * M ((slotSwap n).flip i) j := by
  rw [Matrix.mul_apply]
  simp [slot_entry,ite_mul]

theorem fixed_lift (M : Matrix (Fin 4) (Fin 4) ℂ) (h : spinSwap.fixed M) :
    (slotSwap n).fixed (liftSpin M) := by
  intro i j
  simp only [liftSpin,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply]
  split
  · exact h _ _
  simp

theorem fixed_shift [NeZero n] (U : Config n) (μ : Fin 4) :
    (slotSwap n).fixed (shift U μ) := by
  intro i j
  simp only [shift,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply,
    spinSwap.flip.injective.eq_iff]
  split
  · next h =>
      by_cases e : (coord i.1 μ).val + 1 = n <;> simp [h.2,spinSwap.square,spinSeam,e]
  · simp

#print axioms XuGap.OriginalMeasure.spin_entry
#print axioms XuGap.OriginalMeasure.real_gamma
#print axioms XuGap.OriginalMeasure.real_grading
#print axioms XuGap.OriginalMeasure.slot_entry
#print axioms XuGap.OriginalMeasure.left_J
#print axioms XuGap.OriginalMeasure.fixed_lift
#print axioms XuGap.OriginalMeasure.fixed_shift

end XuGap.OriginalMeasure
