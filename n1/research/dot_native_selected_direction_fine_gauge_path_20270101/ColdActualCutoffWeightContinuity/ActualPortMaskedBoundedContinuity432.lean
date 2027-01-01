import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.ContinuousOn
/-! Continuous cutoff times a uniformly bounded function continuous
on its nonzero support is globally continuous. The zero-cutoff branch
does not require regularity of the raw value. -/
namespace Paper
open Filter Set
open scoped Topology
theorem actualPortMaskedBoundedContinuity432 {X E:Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (w:X→ℂ) (f:X→E) (M:ℝ)
    (hw:Continuous w) (hf:ContinuousOn f {x|w x≠0})
    (hb:∀x,w x≠0→‖f x‖≤M) :
    Continuous (fun x=>w x • f x):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx:w x≠0
  · have ho:IsOpen {y|w y≠0}:=isOpen_ne_fun hw continuous_const
    exact hw.continuousAt.smul ((hf x hx).continuousAt (ho.mem_nhds hx))
  · have hz:w x=0:=not_ne_iff.mp hx
    change Tendsto (fun y=>w y • f y) (𝓝 x) (𝓝 (w x • f x))
    rw [hz,zero_smul]
    apply squeeze_zero_norm (fun y=>?_ ) (show Tendsto (fun y=>‖w y‖*M) (𝓝 x) (𝓝 0) from by
      have h : ContinuousAt (fun y=>‖w y‖*M) x := hw.continuousAt.norm.mul continuousAt_const
      simpa [ContinuousAt,hz] using h)
    by_cases hy:w y=0
    · simp [hy]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg _)
end Paper
#print axioms Paper.actualPortMaskedBoundedContinuity432
