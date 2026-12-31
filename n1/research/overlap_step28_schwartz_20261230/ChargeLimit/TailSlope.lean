import Paper.Smooth

/-! Pass a Lipschitz comparison on the actual path through its
real derivative. The paths may take values in different normed spaces. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

theorem through {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {u : E} {v : F} {C : ℝ}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t - f 0‖ ≤ C * ‖g t - g 0‖) : ‖u‖ ≤ C * ‖v‖ := by
  refine le_of_tendsto_of_tendsto hf.tendsto_slope_zero.norm
    (hg.tendsto_slope_zero.norm.const_mul C) ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  rw [zero_add,norm_smul,norm_smul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

end ChargeLimit.Tail
