import XuGap.SlotContraction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The occupied slots of the original ordered polynomial
-/

variable {N k r : ℕ} [NeZero N]

def posAt (N : ℕ) [NeZero N] (j : ℕ) : Fin N :=
  ⟨j % N, Nat.mod_lt _ (NeZero.pos _)⟩

theorem posAt_val {j : ℕ} (h : j < N) : (posAt N j).val = j := Nat.mod_eq_of_lt h

theorem posAt_index (i : Fin N) : posAt N i.val = i :=
  Fin.ext (posAt_val i.isLt)

def first (N k : ℕ) [NeZero N] (j : Fin r) := posAt N (k+2*j.val)
def second (N k : ℕ) [NeZero N] (j : Fin r) := posAt N (k+2*j.val+1)

theorem first_val (h : k + 2*r = N) (j : Fin r) :
    (first N k j).val = k+2*j.val := posAt_val (by omega)

theorem second_val (h : k + 2*r = N) (j : Fin r) :
    (second N k j).val = k+2*j.val+1 := posAt_val (by omega)

theorem prefix_val (h : k + 2*r = N) (j : Fin k) :
    (posAt N j.val).val = j.val := posAt_val (by omega)

theorem first_injective (h : k + 2*r = N) :
    Function.Injective (first (r := r) N k) := by
  intro a b e
  have t := congrArg Fin.val e
  rw [first_val h,first_val h] at t
  omega

theorem second_injective (h : k + 2*r = N) :
    Function.Injective (second (r := r) N k) := by
  intro a b e
  have t := congrArg Fin.val e
  rw [second_val h,second_val h] at t
  omega

theorem prefix_injective (h : k + 2*r = N) :
    Function.Injective (fun i : Fin k => posAt N i.val) := by
  intro a b e
  exact Fin.ext ((prefix_val h a).symm.trans ((congrArg Fin.val e).trans (prefix_val h b)))

theorem first_second (h : k + 2*r = N) (i j : Fin r) :
    first N k i ≠ second N k j := by
  intro e
  have t := congrArg Fin.val e
  rw [first_val h,second_val h] at t
  omega

theorem prefix_first (h : k + 2*r = N) (i : Fin k) (j : Fin r) :
    posAt N i.val ≠ first N k j := by
  intro e
  have t := congrArg Fin.val e
  rw [prefix_val h,first_val h] at t
  omega

theorem prefix_second (h : k + 2*r = N) (i : Fin k) (j : Fin r) :
    posAt N i.val ≠ second N k j := by
  intro e
  have t := congrArg Fin.val e
  rw [prefix_val h,second_val h] at t
  omega

theorem sum_pairs (f : ℕ → ℂ) (r : ℕ) :
    ∑ j : Fin (2*r), f j.val =
      ∑ j : Fin r, (f (2*j.val) + f (2*j.val+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Fin.sum_univ_add,Fin.sum_univ_two,Fin.sum_univ_castSucc
      (f := fun j : Fin (r+1) => f (2*j.val) + f (2*j.val+1))]
    exact congrArg (· + (f (2*r) + f (2*r+1))) ih

theorem sum_slots (h : k + 2*r = N) (f : Fin N → ℂ) :
    ∑ j, f j = ∑ j : Fin k, f (posAt N j.val) +
      ∑ j : Fin r, (f (first N k j) + f (second N k j)) := by
  subst N
  have e (j : Fin (k+2*r)) : f j = f (posAt _ j.val) :=
    congrArg f (posAt_index j).symm
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun j _ => e (Fin.castAdd (2*r) j))) ?_
  refine (sum_congr rfl (fun j _ => e (Fin.natAdd k j))).trans ?_
  simpa only [first,second,Nat.add_assoc] using
    sum_pairs (fun i => f (posAt _ (k+i))) r

#print axioms XuGap.OriginalMeasure.posAt_val
#print axioms XuGap.OriginalMeasure.posAt_index
#print axioms XuGap.OriginalMeasure.first_val
#print axioms XuGap.OriginalMeasure.second_val
#print axioms XuGap.OriginalMeasure.prefix_val
#print axioms XuGap.OriginalMeasure.first_injective
#print axioms XuGap.OriginalMeasure.second_injective
#print axioms XuGap.OriginalMeasure.prefix_injective
#print axioms XuGap.OriginalMeasure.first_second
#print axioms XuGap.OriginalMeasure.prefix_first
#print axioms XuGap.OriginalMeasure.prefix_second
#print axioms XuGap.OriginalMeasure.sum_pairs
#print axioms XuGap.OriginalMeasure.sum_slots

end XuGap.OriginalMeasure
