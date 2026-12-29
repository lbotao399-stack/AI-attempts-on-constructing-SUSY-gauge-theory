import XuGap.Sprint05Extension
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
Two ordered species, one outgoing and one incoming slot of each species
at every occurrence. The first outgoing red slot is opened with its mate.
-/
open Finset Equiv

namespace XuGap.Sprint05

abbrev Site (n : ℕ) := Option (Fin n)
variable {n : ℕ}

def visit (p : Perm (Fin n)) : Fin (n+1) ≃ Site n :=
  (finSuccEquiv n).trans (Equiv.optionCongr p)

def tour (p : Perm (Fin n)) : Perm (Site n) :=
  ((visit p).symm.trans (finRotate (n+1))).trans (visit p)

theorem tour_next (p : Perm (Fin n)) (i : Fin n) :
    tour p (visit p i.castSucc) = visit p i.succ := by
  change visit p (finRotate (n+1) ((visit p).symm (visit p i.castSucc))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (visit p) (finRotate_of_lt i.isLt)

theorem tour_injective (n : ℕ) : Function.Injective (@tour n) := by
  intro p q heq
  have hv (i : Fin (n+1)) : visit p i = visit q i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← tour_next, ← tour_next q, ih, heq]
  apply Equiv.ext
  intro i
  have := hv i.succ
  simpa [visit] using this

theorem tour_cut (p : Perm (Fin n)) (A : Finset (Site n)) (ha : A.Nonempty)
    (hb : ∃ x, x ∉ A) : 2 ≤ ∑ x, split A x (tour p x) := by
  have hpos : 0 < ∑ x, split A x (tour p x) := by
    by_contra! hz
    have hstep (x : Site n) : hit A x = hit A (tour p x) := by
      have hs := single_le_sum (f := fun y => split A y (tour p y))
        (fun y _ => Nat.zero_le _) (mem_univ x)
      by_contra hn
      have ht : split A x (tour p x) = 1 := if_neg hn
      have hx : split A x (tour p x) ≤ 0 := hs.trans hz
      omega
    have hv (i : Fin (n+1)) : hit A (visit p i) = hit A none := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← tour_next, ← hstep, ih]
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    have he := (hv ((visit p).symm x)).trans (hv ((visit p).symm y)).symm
    rw [apply_symm_apply, apply_symm_apply] at he
    simp [hit, hx, hy] at he
  have hbal : (∑ x, split A x (tour p x)) +
      2 * (∑ x, hit A x * hit A (tour p x)) = 2 * (∑ x, hit A x) := by
    calc
      _ = ∑ x, (hit A x + hit A (tour p x)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ A <;> by_cases hy : tour p x ∈ A <;>
          simp [split, hit, hx, hy]
      _ = _ := by rw [sum_add_distrib, Equiv.sum_comp (tour p) (hit A), two_mul]
  omega

abbrev Orders (n : ℕ) := Perm (Fin n) × Perm (Fin n)

def ends (p : Orders n) (e : Bool × Site n) : Site n :=
  if e.1 then tour p.1 e.2 else tour p.2 e.2

def internal (n : ℕ) : Finset (Bool × Site n) := univ.erase (true, none)

theorem quartic_primitive (p : Orders n) :
    Primitive Prod.snd (ends p) (internal n) none (tour p.1 none) := by
  intro A ha hb
  have hred := tour_cut p.1 A ha hb
  have hblue := tour_cut p.2 A ha hb
  let f := fun e : Bool × Site n => split A e.2 (ends p e)
  have hall : 4 ≤ ∑ e, f e := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [f, ends, if_true, Bool.false_eq_true, if_false]
    omega
  rw [← sum_erase_add _ f (mem_univ (true, none))] at hall
  have hh : f (true, none) ≤ hit A none + hit A (tour p.1 none) := by
    by_cases hx : none ∈ A <;> by_cases hy : tour p.1 none ∈ A <;>
      simp [f, ends, split, hit, hx, hy]
  change 4 ≤ (∑ e ∈ internal n, f e) + _ + _
  unfold internal
  omega

theorem ends_injective (n : ℕ) : Function.Injective (@ends n) := by
  intro p q h
  apply Prod.ext
  · apply tour_injective
    apply Equiv.ext
    intro x
    exact congrFun h (true, x)
  · apply tour_injective
    apply Equiv.ext
    intro x
    exact congrFun h (false, x)

theorem quartic_floor (n : ℕ) :
    (univ.image (@ends n)).card = Nat.factorial n * Nat.factorial n := by
  rw [card_image_of_injective _ (ends_injective n), card_univ]
  simp [Orders, Fintype.card_perm]

end XuGap.Sprint05

#print axioms XuGap.Sprint05.tour_next
#print axioms XuGap.Sprint05.tour_injective
#print axioms XuGap.Sprint05.tour_cut
#print axioms XuGap.Sprint05.quartic_primitive
#print axioms XuGap.Sprint05.ends_injective
#print axioms XuGap.Sprint05.quartic_floor
