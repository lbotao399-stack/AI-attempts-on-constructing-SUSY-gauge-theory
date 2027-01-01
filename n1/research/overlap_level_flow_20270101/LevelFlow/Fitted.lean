import LevelFlow.Embedding
import LevelFlow.Expansion

/-! The full change of field labels uses the same matched readings at every profile order. Its turn follows from the input transfer and the spin of the normalized family. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} (A : Start d)

theorem Start.each (h : A.regular) {n : ℕ} (p : 0 < n) (k : n ≤ d)
    (v : Label) (z : Menu true n) :
    A.e n (lQuarter v) z = quarter (ReadingFit.level z) (A.e n v z) :=
  congrFun (A.e_turn h p k v) (output z)

theorem Start.insert_turn (h : A.regular) (r : ℂ) (i j : Index Unit d)
    (x : Field (field j)) :
    A.insert r i j (quarter (field j) x) = quarter (field i) (A.insert r i j x) := by
  by_cases u : lower i j
  · rw [A.insert_at r u,A.insert_at r u,quarter_val,
      A.each h (pos j) (small j),map_smul]
    rfl
  · rw [A.absent r u,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem Start.E_turn (h : A.regular) (r : ℂ) (x : Rows Field Unit d) :
    A.E r (action quarter Unit d x) = action quarter Unit d (A.E r x) := by
  funext i
  change _ = quarter (field i) (A.E r x i)
  rw [A.E_at,A.E_at,map_sum]
  exact Finset.sum_congr rfl (fun j _ => A.insert_turn h r i j (x j))

theorem Start.anchor_independent (r t : ℂ) (v : Label) :
    A.E r (anchor d v) = A.E t (anchor d v) := by
  funext i
  rw [A.E_at,A.E_at]
  apply Finset.sum_congr rfl
  intro j _
  by_cases u : lower i j
  · rw [anchor_at]
    split
    next e => rw [A.insert_at r u,A.insert_at t u,e,order_zero,pow_zero,pow_zero]
    · rw [map_zero,map_zero]
  · rw [A.absent r u,A.absent t u]

end LevelFlow

#print axioms LevelFlow.Start.each
#print axioms LevelFlow.Start.insert_turn
#print axioms LevelFlow.Start.E_turn
#print axioms LevelFlow.Start.anchor_independent
