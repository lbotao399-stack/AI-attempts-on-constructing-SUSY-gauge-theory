import ExactContacts.MassMatrix
import XuGap.ActualU2ChargeOrientation

/-! # The two positive spin slots, in the U01 basis -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

abbrev Point (n : ℕ) := Site n × Fin 3

def first (p : Point n) : Slot n := (p.1,0,p.2)
def second (p : Point n) : Slot n := (p.1,1,p.2)

theorem first_ne_second (p q : Point n) : first p ≠ second q :=
  fun e => (by decide : (0 : Fin 4) ≠ 1) (congrArg (fun i : Slot n => i.2.1) e)

theorem first_inj : Function.Injective (first (n := n)) :=
  fun _ _ e => congrArg (fun i : Slot n => (i.1,i.2.2)) e

theorem charge_column (p : Point n) (i : Slot n) :
    (-charge) i (second p) = (if i = first p then 1 else 0) ∧
    (-charge) i (first p) = (if i = second p then (-1 : ℂ) else 0) := by
  rcases i with ⟨x,k,c⟩
  fin_cases k <;>
    simp [charge,liftSpin,XuGap.ActualU2ChargeOrientation.chargeSpin_literal,
      first,second,Prod.mk.injEq] <;> split <;> simp

theorem charge_right (F : Op n) (i : Slot n) (p : Point n) :
    (F * -charge : Op n) i (second p) = F i (first p) := by
  simp [Matrix.mul_apply,(charge_column p _).1]

theorem charge_left (F : Op n) (i : Slot n) (p : Point n) :
    (F * -charge : Op n) i (first p) = - F i (second p) := by
  simp [Matrix.mul_apply,(charge_column p _).2]

def Positive (i : Slot n) : Prop := i.2.1 = 0 ∨ i.2.1 = 1

theorem first_pos (p : Point n) : Positive (first p) := Or.inl rfl
theorem second_pos (p : Point n) : Positive (second p) := Or.inr rfl

theorem chir_entry {i : Slot n} (u : Positive i) (j : Slot n) :
    chir i j = (if j = i then 1 else 0) ∧ chir j i = (if j = i then 1 else 0) := by
  rcases i with ⟨x,k,c⟩
  rcases j with ⟨y,l,d⟩
  change k = 0 ∨ k = 1 at u
  rcases u with rfl | rfl <;> fin_cases l <;>
    simp [chir,liftSpin,gradingSpin,eq_comm (a := x),eq_comm (a := c)]

variable {D F : Op n} {m : ℝ} {i j : Slot n}

theorem star_entry (h : Resolvent D F m) (u : Positive i) (v : Positive j) :
    star F i j = F i j := by
  have t := congrFun (congrFun h.inverse_chiral i) j
  simpa [Matrix.mul_apply,(chir_entry u _).1,(chir_entry v _).2] using t

theorem gram_entry (h : Resolvent D F m) (u : Positive i) (v : Positive j) :
    gram D F m i j = (F - 1) i j := by
  have t := congrFun (congrFun (sum_gram h.gw h.inverse) i) j
  simp only [star_sub,star_one,Matrix.add_apply,Matrix.sub_apply,star_entry h u v] at t
  rw [Matrix.sub_apply]
  linear_combination -t / 2

end ExactContacts.Marked
