import ExactContacts.MarkedPair
import ExactContacts.Saturation

/-! # Four, all positive, detected by the two marked doublets -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D : Op n} {p q : Point n}

theorem second_inj : Function.Injective (second (n := n)) :=
  fun _ _ e => congrArg (fun i : Slot n => (i.1,i.2.2)) e

theorem first_row (p : Point n) : unitRow (first p) ᵥ* charge = -unitRow (second p) := by
  rw [unitRow,Matrix.single_one_vecMul]
  funext j
  rw [show charge (first p) j = (-charge) j (first p) by
    rw [← charge_transpose,Matrix.transpose_apply],(charge_column p j).2]
  simp [unitRow,Pi.single_apply]
  split <;> simp

theorem second_row (p : Point n) : unitRow (second p) ᵥ* charge = unitRow (first p) := by
  rw [unitRow,Matrix.single_one_vecMul]
  funext j
  rw [show charge (second p) j = (-charge) j (second p) by
    rw [← charge_transpose,Matrix.transpose_apply],(charge_column p j).1]
  simp [unitRow,Pi.single_apply]

theorem mark_stack (p : Point n) : mark p = stack [first p,second p] := by
  rw [stack_cons,stack_cons,stack_nil,step,step,centered_empty,centered_apply,
    first_row,map_neg,LinearMap.neg_apply,← sub_eq_add_neg]
  change _ = raw (unitRow (first p)) (slot (second p)) -
    remove (unitRow (second p)) (slot (second p))
  rw [erase_single,show unitRow (second p) (second p) = 1 by simp [unitRow],one_smul]
  rfl

theorem erase_mark {i : Slot n} (a : i ≠ first p) (b : i ≠ second p) :
    remove (unitRow i) (mark p) = 0 := by
  rw [mark_stack]
  apply remove_stack
  intro j t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl | rfl <;> simp [unitRow,Pi.single_apply,Ne.symm a,Ne.symm b]

def quartet (p q : Point n) := [first q,second q,first p,second p]

theorem pair_stack (d : p ≠ q) : mark p * mark q = stack (quartet p q) := by
  have h : step (second q) (mark p) = mark p * slot (second q) := by
    rw [step,centered_apply,second_row,erase_mark (first_inj.ne d.symm)
      (first_ne_second q p),add_zero]
    rfl
  rw [quartet,stack_cons,stack_cons,← mark_stack,h,step,centered_apply,first_row,
    map_neg,LinearMap.neg_apply,erase,erase_mark (Ne.symm (first_ne_second p q))
      (second_inj.ne d.symm),zero_mul,sub_zero,show unitRow (second q) (second q) = 1 by simp [unitRow],one_smul]
  change _ = mark p * slot (second q) * slot (first q) + -mark p
  rw [mul_assoc,show mark q = slot (second q) * slot (first q) - 1 from rfl,mul_sub,mul_one,sub_eq_add_neg]

theorem positive_pure {i : Slot n} (p : Positive i) : chir *ᵥ unitRow i = unitRow i := by
  rw [unitRow,Matrix.mulVec_single_one]
  funext j
  rw [Matrix.transpose_apply,(chir_entry p j).2,Pi.single_apply]

theorem quartet_pure (p q : Point n) : Pure chir (quartet p q) := by
  intro i e
  apply positive_pure
  simp only [quartet,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl <;> first | exact first_pos _ | exact second_pos _

def Active (D : Op n) (p q : Point n) : Prop :=
  Module.finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧
    ∀ z : Test (Slot n), D *ᵥ z = 0 → z (first p) = 0 → z (second p) = 0 →
      z (first q) = 0 → z (second q) = 0 → z = 0

variable [NeZero n]

theorem four_iff (h : GW D chir) (d : p ≠ q) :
    gaussian (charge * D) (mark p * mark q) ≠ 0 ↔ Active D p q := by
  rw [pair_stack d,active_iff h (quartet_pure p q)]
  apply and_congr_right
  intro _
  unfold Sees quartet
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro b z e a c f g
    apply b z e
    rintro j (rfl | rfl | rfl | rfl) <;> assumption
  intro b z e t
  exact b z e (t _ (by simp)) (t _ (by simp)) (t _ (by simp)) (t _ (by simp))

theorem chirality (h : GW D chir) (d : p ≠ q) (a : Active D p q)
    (z : Test (Slot n)) (u : D *ᵥ z = 0) : chir *ᵥ z = z := by
  have k := (four_iff h d).mpr a
  rw [pair_stack d] at k
  exact all_fixed h (quartet_pure p q) k z u

end ExactContacts.Marked
