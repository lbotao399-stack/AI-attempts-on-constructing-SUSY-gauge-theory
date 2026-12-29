import XuGap.HaarSupport
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integration of a transported gauge derivative on the actual compact link set

The direction may be supported on a single link. The derivative in this
lemma already includes the density, including its zeros.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured

theorem left_links (n : ℕ) : Measure.IsMulLeftInvariant (linkMeasure n) := by
  unfold linkMeasure gaugeHaar
  infer_instance

theorem translate_links {n : ℕ} (f : Config n → ℂ) (g : Config n) :
    (∫ U, f (g*U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  letI := left_links n
  exact integral_mul_left_eq_self f g

/-- The derivative along a one-parameter group at any time is the same
linear variation at the translated field. No integrability assumption
on a logarithmic force is needed. -/
theorem haar_derivative {n : ℕ} (g : ℝ → Config n) (f d : Config n → ℂ)
    (hf : Continuous f) (hd : Continuous d)
    (h : ∀ t U, HasDerivAt (fun s => f (g s*U)) (d (g t*U)) t) :
    (∫ U, d U ∂linkMeasure n) = 0 := by
  letI := links_probability n
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hd.norm.continuousOn
  have hc (t : ℝ) : Continuous (fun U => f (g t * U)) :=
    hf.comp (continuous_const.mul continuous_id)
  have hdc : Continuous (fun U => d (g 0 * U)) :=
    hd.comp (continuous_const.mul continuous_id)
  have hbd (U : Config n) (t : ℝ) : ‖d (g t*U)‖ ≤ C :=
    hC ⟨g t * U,Set.mem_univ _,rfl⟩
  have hi : Integrable (fun U => f (g 0 * U)) (linkMeasure n) :=
    (hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t U => f (g t*U)) (F' := fun t U => d (g t*U)) (x₀ := (0 : ℝ))
    (bound := fun _ => C) (μ := linkMeasure n) (show (0:ℝ) < 1 from zero_lt_one)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) hi hdc.aestronglyMeasurable
    (Eventually.of_forall fun U t _ => hbd U t) (integrable_const _)
    (Eventually.of_forall fun U t _ => h t U)).2
  simp only [translate_links] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem shift_derivative {n : ℕ} (g : ℝ → Config n)
    (hg : ∀ s t, g (s+t) = g s * g t)
    (f d : Config n → ℂ) (h : ∀ U, HasDerivAt (fun s => f (g s*U)) (d U) 0)
    (t : ℝ) (U : Config n) :
    HasDerivAt (fun s => f (g s*U)) (d (g t*U)) t := by
  have hp : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have hk : HasDerivAt (fun s => f (g s * (g t*U))) (d (g t*U)) (t-t) := by
    rw [sub_self]
    exact h _
  have hm := hk.scomp_of_eq t hp rfl
  simpa only [Function.comp_def,← mul_assoc,← hg,sub_add_cancel,one_smul] using hm

theorem original_haar_ward {n : ℕ} (g : ℝ → Config n)
    (hg : ∀ s t, g (s+t) = g s * g t)
    (f d : Config n → ℂ) (hf : Continuous f) (hd : Continuous d)
    (h : ∀ U, HasDerivAt (fun s => f (g s*U)) (d U) 0) :
    (∫ U, d U ∂linkMeasure n) = 0 :=
  haar_derivative g f d hf hd (shift_derivative g hg f d h)

#print axioms XuGap.Measured.left_links
#print axioms XuGap.Measured.translate_links
#print axioms XuGap.Measured.haar_derivative
#print axioms XuGap.Measured.shift_derivative
#print axioms XuGap.Measured.original_haar_ward

end XuGap.Measured
