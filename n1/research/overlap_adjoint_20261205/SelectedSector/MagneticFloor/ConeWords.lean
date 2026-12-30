import Mathlib

/-! Finite positive real combinations, before completion.
Multiplication concatenates the two channel strings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {s : Set B}

def coneWords (s : Set B) : Set B :=
  {x | ∀ p : Set B, (0:B) ∈ p → s ⊆ p → (∀ a ∈ p, ∀ b ∈ p, a+b ∈ p) →
    (∀ t : ℝ, 0 ≤ t → ∀ a ∈ p, t • a ∈ p) → x ∈ p}

theorem cone_atom : s ⊆ coneWords s := fun _ hx _ _ incl _ _ => incl hx

theorem cone_zero : (0:B) ∈ coneWords s := fun _ h _ _ _ => h

theorem cone_add {x y : B} (hx : x ∈ coneWords s) (hy : y ∈ coneWords s) : x+y ∈ coneWords s :=
  fun p h i a m => a _ (hx p h i a m) _ (hy p h i a m)

theorem cone_smul {x : B} {t : ℝ} (ht : 0 ≤ t) (hx : x ∈ coneWords s) : t • x ∈ coneWords s :=
  fun p h i a m => m t ht _ (hx p h i a m)

theorem cone_mul (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {x y : B} (hx : x ∈ coneWords s) (hy : y ∈ coneWords s) : x*y ∈ coneWords s := by
  refine hx {a | a*y ∈ coneWords s} ?_ ?_ ?_ ?_
  · simpa only [mem_setOf_eq,zero_mul] using (cone_zero (s:=s))
  · intro a ha
    refine hy {b | a*b ∈ coneWords s} ?_ (fun b hb => cone_atom (mul a ha b hb)) ?_ ?_
    · simpa only [mem_setOf_eq,mul_zero] using (cone_zero (s:=s))
    · intro b hb c hc
      rw [mem_setOf_eq,mul_add]
      exact cone_add hb hc
    · intro t ht b hb
      rw [mem_setOf_eq,mul_smul_comm]
      exact cone_smul ht hb
  · intro a ha b hb
    rw [mem_setOf_eq,add_mul]
    exact cone_add ha hb
  · intro t ht a ha
    rw [mem_setOf_eq,smul_mul_assoc]
    exact cone_smul ht ha

theorem cone_sum {ι : Type*} (w : Finset ι) (z : ι → B) (h : ∀ j, z j ∈ coneWords s) :
    ∑ j ∈ w, z j ∈ coneWords s := by
  classical
  induction w using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact cone_zero
  | @insert i w hi ih => rw [Finset.sum_insert hi]; exact cone_add (h i) ih

#print axioms XuGap.SelectedSector.coneWords
#print axioms XuGap.SelectedSector.cone_atom
#print axioms XuGap.SelectedSector.cone_zero
#print axioms XuGap.SelectedSector.cone_add
#print axioms XuGap.SelectedSector.cone_smul
#print axioms XuGap.SelectedSector.cone_mul
#print axioms XuGap.SelectedSector.cone_sum
end XuGap.SelectedSector
