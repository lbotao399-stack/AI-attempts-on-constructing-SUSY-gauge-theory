import TargetPlaneJets.Secant
import TargetGradedClusters.Modes

/-! Assemble all real momentum directions into a continuous linear functional. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
def coordinate (i : Fin d) : Chart d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def gradient (v : Fin d → ℂ) : Chart d →L[ℝ] ℂ :=
  ∑ i, v i • coordinate i

theorem gradient_apply (v : Fin d → ℂ) (y : Chart d) :
    gradient v y = ∑ i, (y i:ℂ) * v i := by
  simp only [gradient,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gradient_norm (v : Fin d → ℂ) :
    ‖gradient v‖ ≤ ∑ i, ‖v i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [gradient_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)

theorem gradient_cont {α : Type*} [TopologicalSpace α] {F : α → Fin d → ℂ}
    (h : ∀ i, Continuous (fun x => F x i)) : Continuous fun x => gradient (F x) := by
  unfold gradient
  exact continuous_finsetSum _ fun i _ => (h i).smul continuous_const

theorem gradient_smooth {m : ℕ} {F : Chart d → Fin d → ℂ}
    (h : ∀ i, ContDiff ℝ m (fun x => F x i)) :
    ContDiff ℝ m (fun x => gradient (F x)) := by
  unfold gradient
  exact ContDiff.sum fun i _ => (h i).smul contDiff_const

end
end TargetPlaneJets

#print axioms TargetPlaneJets.coordinate
#print axioms TargetPlaneJets.gradient
#print axioms TargetPlaneJets.gradient_apply
#print axioms TargetPlaneJets.gradient_norm
#print axioms TargetPlaneJets.gradient_cont
#print axioms TargetPlaneJets.gradient_smooth
