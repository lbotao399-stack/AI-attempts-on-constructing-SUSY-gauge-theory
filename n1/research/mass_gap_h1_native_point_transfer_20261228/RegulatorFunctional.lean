import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Fix a single ultrafilter at infinity for all tests on a compact range. No topology on the underlying coupling space is used. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [T2Space X] [BorelSpace X] in
theorem compact_ulimit (s : Ultrafilter ℕ) (a : ℕ → Ω → X) (ma : ∀ k, Measurable (a k))
    (f : CompactlySupportedContinuousMap X ℝ) :
    ∃ r : ℝ, Tendsto (fun k => ∫ z, f z ∂μ.map (a k)) (s : Filter ℕ) (𝓝 r) := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  let g := fun k => ∫ z, f z ∂μ.map (a k)
  have hm : (Ultrafilter.map g s : Filter ℝ) ≤ 𝓟 (Metric.closedBall 0 (C * μ.real univ)) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    refine Eventually.of_forall fun k => ?_
    change g k ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall,dist_zero_right]
    have eq : (μ.map (a k)).real univ = μ.real univ := by
      rw [measureReal_def,Measure.map_apply (ma k) MeasurableSet.univ,preimage_univ]
      rfl
    rw [← eq]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => h z (mem_univ z))
  obtain ⟨r,_,hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r,hr⟩

omit [T2Space X] in
theorem limit_functional (s : Ultrafilter ℕ) (a : ℕ → Ω → X) (ma : ∀ k, Measurable (a k)) :
    ∃ L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ,
      (∀ f, 0 ≤ f → 0 ≤ L f) ∧
      ∀ f, Tendsto (fun k => ∫ z, f z ∂μ.map (a k)) (s : Filter ℕ) (𝓝 (L f)) := by
  choose l hl using compact_ulimit μ s a ma
  have hi (k : ℕ) (f : CompactlySupportedContinuousMap X ℝ) : Integrable f (μ.map (a k)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hl (f+g))
        exact ((hl f).add (hl g)).congr' (Eventually.of_forall fun k =>
          (integral_add (hi k f) (hi k g)).symm)
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (hl (c • f))
        exact ((hl f).const_mul c).congr' (Eventually.of_forall fun k =>
          (integral_const_mul c (fun x => f x)).symm) }
  refine ⟨L,fun f hf => ?_,hl⟩
  exact ge_of_tendsto' (hl f) (fun _ => integral_nonneg (fun x => hf x))

#print axioms XuGap.NativeSchwartz.compact_ulimit
#print axioms XuGap.NativeSchwartz.limit_functional
end XuGap.NativeSchwartz
