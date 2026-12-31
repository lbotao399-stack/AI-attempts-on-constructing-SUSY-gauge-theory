import ChargeLimit.ScalarAxis
import ChargeLimit.ScalarStep

/-! Each real line in the spatial phase has frequency bounded
by the energy times the norm of its direction. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
namespace ScalarStep
variable {s t : ℝ}

variable {z : ℝ → Three → ℂ}

namespace Sample
variable (h : Sample z) (hp : 0 < timer z 1)
include h hp

lemma displaced (a : Three) : ‖ratio z a - 1‖ ≤ Real.exp (‖a‖ * level z) - 1 := by
  by_cases ha : a = 0
  · simp [ha,h.unit hp]
  exact h.bound hp (norm_pos_iff.mpr ha) le_rfl

theorem continuous : Continuous (ratio z) := by
  have hz : Tendsto (ratio z) (𝓝 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he : Continuous fun a : Three => Real.exp (‖a‖ * level z) - 1 := by fun_prop
    refine squeeze_zero (fun _ => norm_nonneg _) (h.displaced hp) ?_
    simpa using he.tendsto 0
  rw [continuous_iff_continuousAt]
  intro a
  have ht : Tendsto (fun x : Three => x - a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a
  have hh := (hz.comp ht).mul_const (ratio z a)
  simpa only [ContinuousAt,Function.comp_def,← h.add hp,sub_add_cancel,one_mul] using hh

theorem frequency (a : Three) :
    ∃ p : ℝ, |p| ≤ ‖a‖ * level z ∧ ∀ t : ℝ, ratio z (t • a) = exp (I*p*t) := by
  let g := fun t : ℝ => ratio z (t • a)
  have hc : Continuous g := (h.continuous hp).comp (continuous_id.smul continuous_const)
  have hu : g 0 = 1 := by simp [g,h.unit hp]
  have ha (s t : ℝ) : g (s+t) = g s * g t := by simp only [g,add_smul,h.add hp]
  have hd := (differentiable hc hu ha 0).hasDerivAt
  obtain ⟨p,he,hg⟩ := Spectral.exponential hu ha (fun _ => h.conjugate hp _) hd
  refine ⟨p,?_,hg⟩
  rw [he] at hd
  have hb : ‖I * p‖ ≤ ‖a‖ * level z := by
    refine slope_bound hu hd fun r hr => ?_
    have hs := h.displaced hp (r • a)
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_assoc] at hs
  simpa using hb

end Sample
end ScalarStep
end ChargeLimit.Heat
