import XuGap.OccupiedProduct

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Why the two positions of a quadratic insertion have the same weight
-/

open Equiv
variable {N k r : ℕ}

def Skew (A : Kernel N) := ∀ i j, A j i = - A i j

theorem reindex_alternate (F : (Fin N → Fin N) → ℂ) (ρ : SlotPerm N) :
    alternate F = orientation ρ * alternate (fun i => F (i ∘ ρ)) := by
  unfold alternate
  rw [← Equiv.sum_comp (Equiv.mulRight ρ) (fun π => orientation π * F π),mul_sum]
  apply sum_congr rfl
  intro π _
  change orientation (π * ρ) * F (π ∘ ρ) = _
  rw [orientation_mul]
  ring

theorem reindex_update (ρ : SlotPerm N) (a b : Fin N) (i : Fin N → Fin N) :
    Function.update (i ∘ ρ) a b = (Function.update i (ρ a) b) ∘ ρ := by
  funext x
  simp [Function.update_apply,ρ.injective.eq_iff]

variable [NeZero N] (A : Kernel N) (f : Rows N k)

theorem reindex_insertion (ρ : SlotPerm N) (b : Fin N) (u : Row N) (a : Fin N)
    (e : ∀ i, orientation ρ * integrand A r f (i ∘ ρ) = integrand A r f i) :
    alternate (insertion A r f b u a) = alternate (insertion A r f b u (ρ a)) := by
  rw [reindex_alternate _ ρ]
  unfold alternate
  rw [mul_sum]
  apply sum_congr rfl
  intro π _
  dsimp only [insertion]
  rw [reindex_update,Function.comp_apply,← e (Function.update π (ρ a) b)]
  ring

theorem singles_fixed (ρ : SlotPerm N) (e : ∀ j : Fin k, ρ (posAt N j.val) = posAt N j.val)
    (i : Fin N → Fin N) : singles f (i ∘ ρ) = singles f i := by
  apply prod_congr rfl
  intro a _
  rw [Function.comp_apply,e a]

theorem flip_pair (h : k + 2*r = N) (s : Skew A) (j : Fin r) (i : Fin N → Fin N) :
    pairs A k r (i ∘ swap (first N k j) (second N k j)) = -pairs A k r i := by
  unfold pairs
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun l : Fin r =>
    A (i (first N k l)) (i (second N k l))) (mem_univ j)]
  simp only [Function.comp_apply,swap_apply_left,swap_apply_right]
  rw [s (i (first N k j)) (i (second N k j)),neg_mul]
  congr 2
  apply prod_congr rfl
  intro l hl
  have t := (mem_erase.mp hl).1
  rw [swap_apply_of_ne_of_ne ((first_injective h).ne t) (first_second h l j),
    swap_apply_of_ne_of_ne (first_second h j l).symm ((second_injective h).ne t)]

theorem second_contraction (h : k + 2*r = N) (s : Skew A) (j : Fin r)
    (b : Fin N) (u : Row N) :
    alternate (insertion A r f b u (second N k j)) =
      alternate (insertion A r f b u (first N k j)) := by
  let ρ := swap (first N k j) (second N k j)
  have e : ρ (second N k j) = first N k j := swap_apply_right _ _
  refine (reindex_insertion A f ρ b u _ ?_).trans (congrArg
    (fun a => alternate (insertion A r f b u a)) e)
  intro i
  have t (a : Fin k) : ρ (posAt N a.val) = posAt N a.val :=
    swap_apply_of_ne_of_ne (prefix_first h a j) (prefix_second h a j)
  unfold integrand
  rw [singles_fixed f ρ t]
  unfold ρ
  rw [flip_pair A h s,orientation_swap (first_second h j j)]
  ring

#print axioms XuGap.OriginalMeasure.reindex_alternate
#print axioms XuGap.OriginalMeasure.reindex_update
#print axioms XuGap.OriginalMeasure.reindex_insertion
#print axioms XuGap.OriginalMeasure.singles_fixed
#print axioms XuGap.OriginalMeasure.flip_pair
#print axioms XuGap.OriginalMeasure.second_contraction

end XuGap.OriginalMeasure
