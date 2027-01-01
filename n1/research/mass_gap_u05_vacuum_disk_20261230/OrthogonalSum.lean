import SeaDisk.TraceNorm

/-! Disjoint matrix support makes the squared trace norm additive for a finite family. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexConjugate
variable {I : Type} [Fintype I] {A B : Matrix I I ℂ}

def Apart (A B : Matrix I I ℂ) := ∀ i j, A i j = 0 ∨ B i j = 0

theorem Apart.plus (h : Apart A B) : squareSum (A+B) = squareSum A+squareSum B := by
  simp only [squareSum_entries,← Finset.sum_add_distrib,Matrix.add_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rcases h i j with e|e <;> simp [e]

theorem Apart.minus (h : Apart A B) : squareSum (A-B) = squareSum A+squareSum B := by
  have t := squareSum_parallelogram A B
  rw [h.plus] at t
  linarith

theorem squareSum_sum {J : Type} (f : J → Matrix I I ℂ) (h : ∀ i j, i ≠ j → Apart (f i) (f j))
    (s : Finset J) : squareSum (∑ i ∈ s, f i) = ∑ i ∈ s, squareSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [squareSum]
  | @insert i s hi ih =>
    have p : Apart (f i) (∑ j ∈ s, f j) := by
      intro x y
      by_cases g : f i x y = 0
      · exact Or.inl g
      right
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j a => (h i j (by rintro rfl; contradiction) x y).resolve_left g
    rw [Finset.sum_insert hi,p.plus,ih,Finset.sum_insert hi]

#print axioms SeaDisk.Apart
#print axioms SeaDisk.Apart.plus
#print axioms SeaDisk.Apart.minus
#print axioms SeaDisk.squareSum_sum

end SeaDisk
end
