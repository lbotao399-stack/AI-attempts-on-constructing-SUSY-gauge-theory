import RareIntegral.Vary

/-! Projection to an entire three-colour block is contractive in the finite-array maximum norm. No dimension or order cost occurs. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open HeldChart (blocks)
variable {J I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (I → ℝ)} (order : J × Fin 3 ≃ I) {x : E} {N : ℕ} {A D : ℝ}
    {z : E → I → ℝ}

theorem block (p : HeldChart.speed N x A D z) (j : J) :
    HeldChart.speed N x A D (fun w => blocks order (z w) j) := by
  let L := (ContinuousLinearMap.proj (R:=ℝ) j).comp (blocks order).toContinuousLinearMap
  have h : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun y => ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun k => norm_le_pi_norm y (order (j,k))
  exact p.linear L h

theorem block_measure {z : S → I → ℝ} (mz : Measurable z) (j : J) :
    Measurable (fun y => blocks order (z y) j) :=
  ((continuous_apply j).comp (blocks order).continuous).measurable.comp mz

omit [NormedSpace ℝ E] in
theorem failed {R : ℝ} (hr : 0 < R) (j : J) (p : ContinuousAt z x)
    (no : ¬ Guarded.large order.toEmbedding R (z x) j) :
    ∀ᶠ w in 𝓝 x, rare R (blocks order (z w) j) = 1 := by
  have e : FrozenLog.square (blocks order (z x) j) < R^2 := lt_of_not_ge no
  have c := FrozenLog.smooth_square.continuous.comp
    ((continuous_apply j).comp (blocks order).continuous)
  filter_upwards [(c.continuousAt.comp p).eventually_lt continuousAt_const e] with w hw
  exact rare_one hr hw.le

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.block
#print axioms XuGap.RareIntegral.block_measure
#print axioms XuGap.RareIntegral.failed
