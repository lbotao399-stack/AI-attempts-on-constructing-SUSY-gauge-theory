import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Commonized actual profile correction, retaining the original ordered
rare-at prefix product and grouping by true physical representative.
Finite algebraic source candidate; physical rare/score law separate.
This dependency-light source has not yet been replayed. -/
namespace ActualColorOrbitRareMassJan02
open scoped BigOperators
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]
variable (chi : E → ℝ)

/-- Exactly the sum of original first-failed-prefix terms whose
physical representative is e, including repeated argument positions. -/
def rareAtMass (e : E) : List E → ℝ
  | [] => 0
  | x::xs => (if x=e then 1-chi x else 0) + chi x * rareAtMass e xs

theorem rareAtMass_sum (a : List E) :
    (∑ e : E, rareAtMass chi e a) = 1-(a.map chi).prod := by
  classical
  induction a with
  | nil => simp [rareAtMass]
  | cons x xs ih =>
    simp only [rareAtMass,List.map_cons,List.prod_cons,Finset.sum_add_distrib,
      ← Finset.mul_sum,ih]
    have hx : (∑ e : E, if x=e then 1-chi x else 0) = 1-chi x := by
      simp [eq_comm]
    rw [hx]
    ring

theorem rareAtMass_range (h : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (e : E) (a : List E) :
    0 ≤ rareAtMass chi e a ∧ rareAtMass chi e a ≤ 1 := by
  induction a with
  | nil => simp [rareAtMass]
  | cons x xs ih =>
    have hm0 := mul_nonneg (h x).1 ih.1
    have hm1 : chi x * rareAtMass chi e xs ≤ chi x :=
      by simpa using mul_le_mul_of_nonneg_left ih.2 (h x).1
    by_cases hx : x=e <;> simp only [rareAtMass,hx,if_true,if_false] <;>
      constructor <;> linarith [(h x).1,(h x).2]

theorem rareAtMass_plateau (e : E) (a : List E) (he : chi e = 1) :
    rareAtMass chi e a = 0 := by
  induction a with
  | nil => simp [rareAtMass]
  | cons x xs ih =>
    by_cases hx:x=e
    · subst x
      simp [rareAtMass,he,ih]
    · simp [rareAtMass,hx,ih]

def commonProfileDifferenceRep (old common : List E) (e : E) : ℝ :=
  rareAtMass chi e common - rareAtMass chi e old

theorem commonProfileDifference_sum (old common : List E) :
    (∑ e : E, commonProfileDifferenceRep chi old common e) =
        (old.map chi).prod - (common.map chi).prod := by
  unfold commonProfileDifferenceRep
  rw [Finset.sum_sub_distrib,rareAtMass_sum,rareAtMass_sum]
  ring

theorem commonProfileDifferenceRep_abs_le_one
    (h : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1)
    (old common : List E) (e : E) :
    |commonProfileDifferenceRep chi old common e| ≤ 1 := by
  unfold commonProfileDifferenceRep
  have h1 := rareAtMass_range chi h e common
  have h2 := rareAtMass_range chi h e old
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem commonProfileDifferenceRep_zero (old common : List E)
    (e : E) (he : chi e = 1) :
    commonProfileDifferenceRep chi old common e = 0 := by
  simp [commonProfileDifferenceRep,rareAtMass_plateau,he]

theorem commonProfileDifference_total_abs_le_two
    (h : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1) (old common : List E) :
    (∑ e : E, |commonProfileDifferenceRep chi old common e|) ≤ 2 := by
  calc
    _ ≤ ∑ e : E, (rareAtMass chi e common + rareAtMass chi e old) := by
      apply Finset.sum_le_sum
      intro e he
      unfold commonProfileDifferenceRep
      have h1 := rareAtMass_range chi h e common
      have h2 := rareAtMass_range chi h e old
      exact abs_le.mpr ⟨by linarith [h1.1],by linarith [h2.1]⟩
    _ = (1-(common.map chi).prod)+(1-(old.map chi).prod) := by
      rw [Finset.sum_add_distrib,rareAtMass_sum,rareAtMass_sum]
    _ ≤ 2 := by
      have hp : ∀ a : List E, 0 ≤ (a.map chi).prod := by
        intro a
        induction a with
        | nil => simp
        | cons x xs ih =>
          simpa [List.map_cons,List.prod_cons] using mul_nonneg (h x).1 ih
      linarith [hp old,hp common]
end
end ActualColorOrbitRareMassJan02
