import XuGap.Sprint14Masks
import Mathlib.Data.Nat.Log

/-! Uniform periodic boxes from two ordinary rows. At most four order
tests and one unchanged matrix per axis, even with seam crossings. -/
namespace XuGap.Sprint14

noncomputable section
open scoped Classical

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Site n → Site n → V} {L : ℝ}

def bits (n : ℕ) := Nat.log 2 (2*n) + 1
def axisCost (n : ℕ) : ℝ := 1 + 4 * bits n

theorem rowsFull (hf : Rows F L) : ‖full F‖ ≤ L := by
  simpa [test, full] using hf (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num)

/-- For 2R < n use
  [i < j+R+1] - [i+R < j] + [i+n < j+R+1] + 1 - [i+R < j+n].
The last two parts restore the two distinct wrapped intervals. -/
theorem axisMask (hf : Rows F L) (R : ℕ) (k : Fin 4) :
    Rows (keep F (fun x y => close n R (x k).val (y k).val)) (axisCost n * L) := by
  by_cases small : 2*R < n
  · have hb : 2*n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) _
    let f := fun x : Site n => (x k).val
    have a := orderMask hf (bits n) f (fun y => f y + R + 1)
      (fun x => by simp only [f]; omega) (fun y => by simp only [f]; omega)
    have b := orderMask hf (bits n) (fun x => f x + R) f
      (fun x => by simp only [f]; omega) (fun y => by simp only [f]; omega)
    have c := orderMask hf (bits n) (fun x => f x + n) (fun y => f y + R + 1)
      (fun x => by simp only [f]; omega) (fun y => by simp only [f]; omega)
    have d := orderMask hf (bits n) (fun x => f x + R) (fun y => f y + n)
      (fun x => by simp only [f]; omega) (fun y => by simp only [f]; omega)
    convert rowsPlus (rowsPlus (rowsMinus a b) c) (rowsMinus hf d) using 1
    · funext x y
      simp only [Pi.add_apply, Pi.sub_apply, keep, close, f]
      split_ifs <;> first | omega | simp
    · unfold axisCost
      ring
  · have e : keep F (fun x y => close n R (x k).val (y k).val) = F := by
      funext x y
      exact if_pos (by unfold close; omega)
    rw [e]
    intro u v hu hv
    refine (hf u v hu hv).trans ?_
    apply le_mul_of_one_le_left ((norm_nonneg _).trans (rowsFull hf))
    unfold axisCost
    simp

theorem boxMask (hf : Rows F L) (R : ℕ) :
    Rows (keep F (near R)) ((axisCost n)^4 * L) := by
  have cut (s : Finset (Fin 4)) :
      Rows (keep F (fun x y => ∀ k ∈ s, close n R (x k).val (y k).val))
        ((axisCost n)^s.card * L) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, pow_zero, one_mul]
      convert hf using 1
      funext x y
      simp [keep]
    | @insert k s hk ih =>
      rw [Finset.card_insert_of_not_mem hk, pow_succ', mul_assoc]
      convert axisMask ih R k using 1
      funext x y
      simp only [keep, Finset.forall_mem_insert]
      split_ifs <;> first | rfl | tauto
  simpa [near] using cut Finset.univ

theorem allRadii (hf : Rows F L) (R : ℕ) :
    ‖inside F R‖ ≤ axisCost n ^ 4 * L ∧
    ‖outside F R‖ ≤ (1 + axisCost n ^ 4) * L := by
  have e : full (keep F (near R)) = inside F R := by
    simp only [full, keep, inside, neighbors, Finset.sum_filter]
  have hi := rowsFull (boxMask hf R)
  rw [e] at hi
  refine ⟨hi, ?_⟩
  rw [complement, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (rowsFull hf) hi)

/-- Exchange minus direct in the original order. Each row input uses
only two independently bounded deterministic profiles. -/
theorem allSplitRadii {a η C : ℝ} (ha : 0 < a) (ex direct : Site n → Site n → V)
    (he : Rows (fun x y => (a ^ (5 : ℝ)) • ex x y) (C * a ^ (4/5 - η)))
    (hd : Rows (fun x y => (a ^ (5 : ℝ)) • direct x y) (C * a ^ (4/5 - η)))
    (R : ℕ) :
    ‖inside (split a ex direct) R‖ ≤ axisCost n ^ 4 * (2*C * a ^ (4/5 - η)) ∧
    ‖outside (split a ex direct) R‖ ≤ (1 + axisCost n ^ 4) * (2*C * a ^ (4/5 - η)) := by
  apply allRadii
  convert rowsMinus he hd using 1
  · funext x y
    simp only [split, splitWeight ha, smul_sub, Pi.sub_apply]
  · ring

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.rowsFull
#print axioms XuGap.Sprint14.axisMask
#print axioms XuGap.Sprint14.boxMask
#print axioms XuGap.Sprint14.allRadii
#print axioms XuGap.Sprint14.allSplitRadii
