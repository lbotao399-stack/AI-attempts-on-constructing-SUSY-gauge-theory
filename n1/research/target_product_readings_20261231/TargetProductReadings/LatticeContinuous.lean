import TargetProductReadings.ProductBaire
import TargetUniformOrder.Regulator

/-! Continuity on a Cartesian product of supported tests uses only the finite lattice sum. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ℕ → TestSpace (Sites k) →ₗ[ℂ] ℂ}

theorem factor_eval (x : Space) (i : Fin k) :
    Continuous (fun u : Inputs D => vals u i x) := by
  have hx : Continuous (fun f : TestSpace Space => f x) :=
    (show Continuous (fun g : BoundedContinuousFunction Space ℂ => g x) from continuous_eval_const x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ).continuous
  exact hx.comp (continuous_subtype_val.comp (continuous_apply i))

theorem Regulator.tensor_continuous (R : Regulator) (c : SU2 → ℝ)
    (l : Fin k → Paper.Field) : Continuous (fun u : Inputs D => R.form c l (Boundary.tensor (vals u))) := by
  simp only [Regulator.literal,latticeCorrelation,Boundary.tensor_apply]
  exact continuous_finsetSum _ fun x _ =>
    (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      factor_eval (position R.mesh (x i)) i)).mul continuous_const

end
end TargetReconstruction.UniformOrder
