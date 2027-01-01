import TargetPlaneJets.Final

/-! Resolve each homogeneous jet on actual momentum axes, including the zero-dimensional plane. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
def productAt {k : ℕ} (p : Chart m) (a : Fin k → Fin m) : ℂ :=
  ∏ j, (p (a j):ℂ)

theorem coordinates (p : Chart m) : ∑ i, p i • unitAxis i = p := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [unitAxis]
  · intro i _ t
    simp [unitAxis,t.symm]
  · simp

theorem expand {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Chart m) ℂ)
    (p : Chart m) :
    A (fun _ => p) =
    ∑ a : Fin k → Fin m, productAt p a * A (fun j => unitAxis (a j)) := by
  have t := A.map_sum (α:=fun _ => Fin m) (fun _ i => p i • unitAxis i)
  simp only [coordinates] at t
  rw [t]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [A.map_smul_univ (fun j => p (a j)) (fun j => unitAxis (a j))]
  rw [Complex.real_smul,Complex.ofReal_prod,productAt]

theorem homogeneous_product {k : ℕ} (a : Fin k → Fin m) : RegularFactor k (fun p => productAt p a) := by
  let P (i : Fin k) := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=ℝ)
    (φ:=fun _ : Fin m => ℝ) (a i))
  have h : (fun p => productAt p a) = tensor 1 P :=
    funext fun p => (one_mul (productAt p a)).symm
  rw [h]
  exact tensor_regular _ P

end
end TargetContactJets

#print axioms TargetContactJets.productAt
#print axioms TargetContactJets.coordinates
#print axioms TargetContactJets.expand
#print axioms TargetContactJets.homogeneous_product
