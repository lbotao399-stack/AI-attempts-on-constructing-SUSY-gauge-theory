import TargetPlaneJets.Pullback

/-! Build homogeneous Ward multipliers from tensors and arbitrary repeated first derivative slots. Keep coefficients and signs verbatim. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
open Finset
def tensor {k : ℕ} (z : ℂ) (p : Fin k → Chart d →L[ℝ] ℂ) (v : Chart d) :=
  z * ∏ i, p i v

theorem tensor_regular {k : ℕ} (z : ℂ) (p : Fin k → Chart d →L[ℝ] ℂ) :
    RegularFactor k (tensor z p) := by
  have w (t : Finset (Fin k)) : ContDiff ℝ ∞ (fun v => ∏ i ∈ t, p i v) := by
    induction t using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert i t hi ih =>
      simp only [prod_insert hi]
      exact (p i).contDiff.mul ih
  refine ⟨contDiff_const.mul (w univ),?_⟩
  intro s v
  simp only [tensor,map_smul,Complex.real_smul,Finset.prod_mul_distrib,
    Finset.prod_const,card_univ,Fintype.card_fin]
  ring

theorem add_terms {k : ℕ} {ι : Type*} (t : Finset ι) (P : ι → Chart d → ℂ)
    (h : ∀ i ∈ t, RegularFactor k (P i)) :
    RegularFactor k (fun p => ∑ i ∈ t, P i p) := by
  refine ⟨ContDiff.sum fun i hi => (h i hi).1,?_⟩
  intro s v
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i h' => (h i h').2 _ _

end
end TargetPlaneJets

#print axioms TargetPlaneJets.tensor
#print axioms TargetPlaneJets.tensor_regular
#print axioms TargetPlaneJets.add_terms
