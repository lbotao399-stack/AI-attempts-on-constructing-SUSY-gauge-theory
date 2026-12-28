import D4Bridge.WeakNormalization

/-! The original ordinary normalization implies the same fixed-profile
comparison even as an exact identity for all sufficiently large radii. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ContDiff ENat Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem ordinary_fixed (κ : ℝ) (hn : ordinaryStress C κ)
    (a : ι) (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ r in atTop, ∀ j, stressAction C κ a g j r = momentumAction (Z:=Z) a g j := by
  filter_upwards [hn a g hg,eventually_ge_atTop (1:ℝ)] with r hr h1
  have hp : 0 < r := by linarith
  intro j
  apply (probe_commutes _ _ _).mpr
  apply hr fixedTime (fun y => hookWall (r⁻¹ • y)) fixedTimeBump.contDiff_normed _
    _ fixedTimeBump.integral_normed _ _ (fixedWindow r) _ j
  · exact (hookWall.contDiff (n := ⊤)).comp (contDiff_const.smul contDiff_id)
  · intro t ht
    by_contra h
    exact (not_le.mpr ht) (abs_le.mpr (fixed_support h1 (show t ∈ Function.support fixedTime from h)))
  · intro y hy
    apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp]
    change _ ≤ r * 2
    rwa [mul_comm r]
  · intro y hy
    apply hookWall.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]
    change r * 3 ≤ _
    rwa [mul_comm r]
  · intro x
    rw [fixedWindow,ordinary_value,hookChi_apply]

theorem normalization_iff (par : testParity C) (κ : ℝ) :
    ordinaryStress C κ ↔ weakNormalization C κ := by
  refine ⟨?_,weak_ordinary C par κ⟩
  intro hn a g hg j u v ε hε b
  obtain ⟨r,h₁,h₂⟩ := ((eventually_ge_atTop b).and (ordinary_fixed C κ hn a g hg)).exists
  exact ⟨r,h₁,by rw [h₂ j,dist_self]; exact hε⟩

theorem normalization_of_limit (κ : ℝ)
    (h : ∀ a (g : SpaceTest), HasCompactSupport ⇑g → ∀ j u v,
      Tendsto (fun r => wordMatrix Z.fields (stressAction C κ a g j r) u v) atTop
        (𝓝 (wordMatrix Z.fields (momentumAction (Z:=Z) a g j) u v))) :
    weakNormalization C κ := by
  intro a g hg j u v ε hε b
  exact ((eventually_ge_atTop b).and (Metric.tendsto_nhds.1 (h a g hg j u v) ε hε)).exists

#print axioms XuGap.NativeSchwartz.ordinary_fixed
#print axioms XuGap.NativeSchwartz.normalization_iff
#print axioms XuGap.NativeSchwartz.normalization_of_limit
end XuGap.NativeSchwartz
