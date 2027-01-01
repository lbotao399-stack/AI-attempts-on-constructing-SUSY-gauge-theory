import TargetPlaneJets.Incidence

/-! Continuous linear pullback on the two conserving planes. This allows different choices of anchor on the two lists. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
variable {m : ℕ}
theorem block_add (f : Fin (m+1) → Fin (n+1)) (P Q : Momentum m) :
    blockSum f (P+Q) = blockSum f P + blockSum f Q := by
  ext j μ
  simp only [blockSum,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem block_scale (f : Fin (m+1) → Fin (n+1)) (s : ℝ) (P : Momentum m) :
    blockSum f (s • P) = s • blockSum f P := by
  ext j μ
  simp only [blockSum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

def merge (f : Fin (m+1) → Fin (n+1)) : Chart (4*m) →L[ℝ] Chart (4*n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => forgetOrigin (blockSum f (insertOrigin p))
    map_add' := by intro p q; rw [insert_add,block_add]; rfl
    map_smul' := by intro s p; rw [insert_scale,block_scale]; rfl }

theorem merge_plane (f : Fin (m+1) → Fin (n+1)) (p : Chart (4*m)) :
    insertOrigin (merge f p) = blockSum f (insertOrigin p) :=
  insert_forget (block_conserving f (conserving p))

theorem restrict_phase (f : Fin (m+1) → Fin (n+1)) (p : Chart (4*m))
    (X : Momentum n) :
    Complex.exp (linearPhase (insertOrigin p) (X ∘ f)) =
      Complex.exp (linearPhase (insertOrigin (merge f p)) X) := by
  rw [merge_plane,linear_diagonal]

end
end TargetPlaneJets

#print axioms TargetPlaneJets.block_add
#print axioms TargetPlaneJets.block_scale
#print axioms TargetPlaneJets.merge
#print axioms TargetPlaneJets.merge_plane
#print axioms TargetPlaneJets.restrict_phase
