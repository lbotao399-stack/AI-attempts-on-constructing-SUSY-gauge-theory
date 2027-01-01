import TargetPlaneJets.Coordinates

/-! Add all incident momenta. Every original slot, including slot zero and the variation profile, has a specified destination. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
variable {m : ℕ}
def blockSum (f : Fin (m+1) → Fin (n+1)) (P : Momentum m) : Momentum n :=
  fun j μ => ∑ i, if f i = j then P i μ else 0

theorem block_conserving (f : Fin (m+1) → Fin (n+1)) {P : Momentum m}
    (h : Conserving P) : Conserving (blockSum f P) := by
  intro μ
  unfold blockSum
  rw [Finset.sum_comm]
  simpa using h μ

theorem linear_diagonal (f : Fin (m+1) → Fin (n+1)) (P : Momentum m)
    (X : Momentum n) :
    linearPhase P (X ∘ f) = linearPhase (blockSum f P) X := by
  unfold linearPhase blockSum
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin (n+1)))]
  simp [apply_ite Complex.ofReal,ite_mul]

theorem insert_add (p q : Chart (4*m)) : insertOrigin (p+q) = insertOrigin p + insertOrigin q := by
  ext j μ
  cases j using Fin.cases with
  | zero =>
    simp only [Pi.add_apply,insert_zero,positionBlock,Finset.sum_add_distrib,neg_add]
  | succ i => rfl

theorem insert_scale (s : ℝ) (p : Chart (4*m)) : insertOrigin (s • p) = s • insertOrigin p := by
  ext j μ
  cases j using Fin.cases with
  | zero =>
    simp only [Pi.smul_apply,smul_eq_mul,insert_zero,positionBlock,← Finset.mul_sum,mul_neg]
  | succ i => rfl

end
end TargetPlaneJets

#print axioms TargetPlaneJets.blockSum
#print axioms TargetPlaneJets.block_conserving
#print axioms TargetPlaneJets.linear_diagonal
#print axioms TargetPlaneJets.insert_add
#print axioms TargetPlaneJets.insert_scale
