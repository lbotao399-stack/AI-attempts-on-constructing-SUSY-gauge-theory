import TwistedVacuum.Descent

/-! One real scalar coordinate at each level. The Lipschitz allowance includes all its roots. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}
variable {a b p r : Arrays X}

structure Extraction (q : Scale) (X : ℕ → ℕ → Type) [∀ s N, PseudoMetricSpace (X s N)] where
  scalar : ∀ s N, X s N → ℝ
  bound : ∀ s N x y, |scalar s N x - scalar s N y| ≤ q.weight s * dist x y

variable (e : Extraction q X)

def Extraction.term (a p : Arrays X) (N s : ℕ) : ℝ :=
  if s ≤ N then e.scalar s N (p s N) - e.scalar s N (a s N) else 0

def Extraction.sum (a p : Arrays X) (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (N+1), (e.scalar s N (p s N) - e.scalar s N (a s N))

theorem Extraction.finite (a p : Arrays X) (N : ℕ) :
    (∑' s, e.term a p N s) = e.sum a p N := by
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [term,if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  intro s hs
  rw [term,if_neg (fun h => hs (Finset.mem_range.mpr (Nat.lt_succ.mpr h)))]

theorem Extraction.majorant (h : SeamBound q a p) (N s : ℕ) :
    |e.term a p N s| ≤ q.cap s := by
  rw [term]
  split
  · next hN =>
    rw [abs_sub_comm]
    exact (e.bound _ _ _ _).trans (h.cap s N hN)
  · rw [abs_zero]
    exact q.cap_nn s

theorem Extraction.summable (h : SeamBound q a p) (N : ℕ) :
    Summable (e.term a p N) := by
  exact Summable.of_norm_bounded _ q.cap_summable
    (fun s => by rw [Real.norm_eq_abs]; exact e.majorant h N s)

theorem Extraction.uniform (h : SeamBound q a p) (N : ℕ) :
    |e.sum a p N| ≤ ∑' s, q.cap s := by
  rw [← e.finite,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (e.summable h N).norm).trans
  exact (e.summable h N).norm.tsum_le_tsum
    (fun s => by rw [Real.norm_eq_abs]; exact e.majorant h N s) q.cap_summable

#print axioms TwistedVacuum.Extraction
#print axioms TwistedVacuum.Extraction.term
#print axioms TwistedVacuum.Extraction.sum
#print axioms TwistedVacuum.Extraction.finite
#print axioms TwistedVacuum.Extraction.majorant
#print axioms TwistedVacuum.Extraction.summable
#print axioms TwistedVacuum.Extraction.uniform

end TwistedVacuum
end
