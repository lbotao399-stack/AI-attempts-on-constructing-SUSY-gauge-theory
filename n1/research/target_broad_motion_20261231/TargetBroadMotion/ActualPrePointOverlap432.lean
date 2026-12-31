import TargetBroadMotion.ActualPrePointKernelPatch432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Approximate-identity overlap uniqueness for `actualLocalKernel`:
if two strict-time rotated chart kernels have equal integrals against
normalized nonnegative functions supported in arbitrarily small
neighborhoods of `x`, then their values at `x` agree.
Provides `actualChartOverlapFromReads` referenced by Packet 206
`ActualPrePointTensorBump432` and Packet 230 `ActualPrePointGlobalChartRead432`. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter Metric
open scoped Topology ContDiff
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualChartOverlapFromReads (o : Ops V) (K : Points V)
    (strict : ∀ k v, ContDiffOn ℝ ∞ (fun x => K k x v) {x | strictTime x})
    (hread : ∀ k (x : Fin k → Space) (n m : UnitDirection) (v : Fin k → V),
      strictTime (directionChart n x) → strictTime (directionChart m x) →
      ∀ s ∈ 𝓝 x, ∃ ρ : (Fin k → Space) → ℝ,
        Integrable ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y, y ∉ s → ρ y = 0) ∧
        (∫ y, ρ y) = 1 ∧
        Integrable (fun y => ρ y • actualLocalKernel o K n y v) ∧
        Integrable (fun y => ρ y • actualLocalKernel o K m y v) ∧
        (∫ y, ρ y • actualLocalKernel o K n y v) =
          (∫ y, ρ y • actualLocalKernel o K m y v)) :
    ∀ k (x : Fin k → Space) (n m : UnitDirection),
      strictTime (directionChart n x) → strictTime (directionChart m x) →
      actualLocalKernel o K n x = actualLocalKernel o K m x := by
  intro k x n m hn hm
  ext v
  let f (y : Fin k → Space) : ℂ := actualLocalKernel o K n y v
  let g (y : Fin k → Space) : ℂ := actualLocalKernel o K m y v
  change f x = g x
  have hfc : ContinuousAt f x :=
    ((strict k (fun i => o.rot (directionSpin n, 1) (v i))).contDiffAt
      ((strictTime_open k).mem_nhds hn)).continuousAt.comp (directionChart_smooth n).continuous.continuousAt
  have hgc : ContinuousAt g x :=
    ((strict k (fun i => o.rot (directionSpin m, 1) (v i))).contDiffAt
      ((strictTime_open k).mem_nhds hm)).continuousAt.comp (directionChart_smooth m).continuous.continuousAt
  by_contra hne
  have hpos : 0 < ‖f x - g x‖ := norm_sub_pos_iff.mpr hne
  let ε : ℝ := ‖f x - g x‖ / 3
  have hε : 0 < ε := by positivity
  have hsf : {y : Fin k → Space | ‖f y - f x‖ < ε} ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ‖f y - f x‖ < ε
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hfc.tendsto ε hε
  have hsg : {y : Fin k → Space | ‖g y - g x‖ < ε} ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ‖g y - g x‖ < ε
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hgc.tendsto ε hε
  obtain ⟨ρ, hρ, hρpos, hρzero, hρint, hIf, hIg, heq⟩ :=
    hread k x n m v hn hm _ (inter_mem hsf hsg)
  have hbound (F : (Fin k → Space) → ℂ) (hIF : Integrable (fun y => ρ y • F y))
      (hclose : ∀ y, ρ y ≠ 0 → ‖F y - F x‖ ≤ ε) :
      ‖(∫ y, ρ y • F y) - F x‖ ≤ ε := by
    have hval : (∫ y, ρ y • (F y - F x)) = (∫ y, ρ y • F y) - F x := by
      have he : (fun y => ρ y • (F y - F x)) = (fun y => ρ y • F y - ρ y • F x) := by
        funext y; exact smul_sub _ _ _
      rw [he, integral_sub hIF (hρ.smul_const (F x)), integral_smul_const, hρint, one_smul]
    rw [← hval]
    have hnorm (y : Fin k → Space) : ‖ρ y • (F y - F x)‖ ≤ ε * ρ y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρpos y), mul_comm ε]
      by_cases hy : ρ y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hclose y hy) (hρpos y)
    calc
      ‖∫ y, ρ y • (F y - F x)‖ ≤ ∫ y, ‖ρ y • (F y - F x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ε * ρ y := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hρ.const_mul ε) (Filter.Eventually.of_forall hnorm)
      _ = ε := by rw [integral_const_mul, hρint, mul_one]
  have hf_est : ‖(∫ y, ρ y • f y) - f x‖ ≤ ε := by
    refine hbound f hIf fun y hy => ?_
    have hm' : y ∈ {y | ‖f y - f x‖ < ε} ∩ {y | ‖g y - g x‖ < ε} := by
      by_contra hn'
      exact hy (hρzero y hn')
    exact le_of_lt hm'.1
  have hg_est : ‖(∫ y, ρ y • g y) - g x‖ ≤ ε := by
    refine hbound g hIg fun y hy => ?_
    have hm' : y ∈ {y | ‖f y - f x‖ < ε} ∩ {y | ‖g y - g x‖ < ε} := by
      by_contra hn'
      exact hy (hρzero y hn')
    exact le_of_lt hm'.2
  have htri : ‖f x - g x‖ ≤ ‖(∫ y, ρ y • f y) - f x‖ + ‖(∫ y, ρ y • g y) - g x‖ := by
    have hsplit : f x - g x = ((∫ y, ρ y • g y) - g x) - ((∫ y, ρ y • f y) - f x) := by
      rw [heq]; ring
    calc
      ‖f x - g x‖ = ‖((∫ y, ρ y • g y) - g x) - ((∫ y, ρ y • f y) - f x)‖ := by rw [hsplit]
      _ ≤ ‖(∫ y, ρ y • g y) - g x‖ + ‖(∫ y, ρ y • f y) - f x‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  dsimp only [ε] at hf_est hg_est
  linarith

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
