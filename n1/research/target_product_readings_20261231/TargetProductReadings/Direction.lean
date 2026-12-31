import TargetUniformOrder.Read

/-! Factor the joint inverse Fourier character over the individual positions in the chosen chart. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

open scoped RealInnerProductSpace

variable {k : ℕ}

def blockMap (i : Fin k) : Space →L[ℝ] Frequency k :=
  (chart (Sites k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin k => Space) i)

theorem joint_chart (y : Sites k) :
    (chart (Sites k)).symm y = ∑ i, blockMap i (y i) := by
  have he : (∑ i, Pi.single i (y i)) = y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [blockMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    ContinuousLinearEquiv.coe_coe,← map_sum,he]

theorem wave_product (y : Sites k) (ξ : Frequency k) :
    wave ((chart (Sites k)).symm y) ξ = ∏ i, wave (blockMap i (y i)) ξ := by
  simp only [joint_chart,wave,Real.fourierChar_apply,inner_sum,Finset.mul_sum,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

end
end TargetReconstruction.UniformOrder
