import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A deletion can charge each unoccupied label once, with its own cost. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {L : Type} [Fintype L] [DecidableEq L]

def classOfSize (L : Type) [Fintype L] [DecidableEq L] (b : Bool) :=
  (univ : Finset (Finset L)).filter fun I => decide (Even I.card) = b

theorem sits (I : Finset L) (b : Bool) :
    I ∈ classOfSize L b ↔ decide (Even I.card) = b := by
  simp [classOfSize]

theorem switch (I : Finset L) (b : Bool) {i : L} (h : i ∈ I) :
    I.erase i ∈ classOfSize L (!b) ↔ I ∈ classOfSize L b := by
  have j : 1 ≤ I.card := card_pos.mpr ⟨i,h⟩
  rw [sits,sits,card_erase_of_mem h]
  cases b <;> simp [Nat.even_sub j]

theorem hole (p : Finset L → ℝ) (b : Bool) (i : L) :
    (∑ I ∈ (classOfSize L b).filter (i ∈ ·), p (I.erase i)) =
    ∑ J ∈ (classOfSize L (!b)).filter (i ∉ ·), p J := by
  refine sum_bij (fun I _ => I.erase i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro I h
    obtain ⟨a,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(switch I b c).mpr a,by simp⟩
  · intro A ha B hb e
    have t := congrArg (insert i) e
    rwa [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2] at t
  · intro J h
    obtain ⟨a,c⟩ := mem_filter.mp h
    have d : i ∈ insert i J := mem_insert_self i J
    have w := erase_insert c
    refine ⟨insert i J,mem_filter.mpr ⟨(switch _ b d).mp ?_,d⟩,w⟩
    rwa [w]

theorem exchange (p : Finset L → ℝ) (b : Bool) (w : L → ℝ) :
    ∑ I ∈ classOfSize L b, ∑ i ∈ I, w i * p (I.erase i) =
      ∑ J ∈ classOfSize L (!b), (∑ i ∈ Jᶜ, w i) * p J := by
  have a (I : Finset L) : ∑ i ∈ I, w i * p (I.erase i) =
      ∑ i, if i ∈ I then w i * p (I.erase i) else 0 := by
    rw [← sum_filter]
    simp
  have c (J : Finset L) : (∑ i ∈ Jᶜ, w i) * p J =
      ∑ i, if i ∉ J then w i * p J else 0 := by
    rw [← sum_filter,sum_mul]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  simp_rw [a,c]
  rw [sum_comm, sum_comm (s:=classOfSize L (!b))]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,← sum_filter,← mul_sum,← mul_sum,hole]

theorem counted (p : Finset L → ℝ) (b : Bool) (hp : ∀ I, 0 ≤ p I) :
    ∑ I ∈ classOfSize L b, ∑ i ∈ I, p (I.erase i) ≤
      Fintype.card L * ∑ J ∈ classOfSize L (!b), p J := by
  have h := exchange p b (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h,mul_sum]
  exact sum_le_sum fun J _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (hp J)

#print axioms PairObserver.classOfSize
#print axioms PairObserver.sits
#print axioms PairObserver.switch
#print axioms PairObserver.hole
#print axioms PairObserver.exchange
#print axioms PairObserver.counted

end PairObserver
end
