import XuGap.ForwardGood

/-!
# An extension costing the flagged mass on only one side

Preserve the first integral by taking a constant on the whole flag.
The constant can depend on the test and on the first measure. It is
the same constant in the projected comparison of the two measures.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X : Type} [MeasurableSpace S] [MeasurableSpace X]
    {p : S → X} {B : Set X} {g : S → ℂ} {v : X → ℂ} {M : ℝ}

theorem flag_average (μ : Measure S) [IsFiniteMeasure μ] (E : Set S)
    (hm : 0 ≤ M) (hg : ∀ s, ‖g s‖ ≤ M) :
    ∃ c : ℂ, ‖c‖ ≤ M ∧ (∫ s in E, g s ∂μ) = μ.real E • c := by
  have h := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ E) (fun s _ => hg s)
  by_cases he : μ.real E = 0
  · rw [he,mul_zero] at h
    exact ⟨0,by simpa using hm,by rw [smul_zero]; exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))⟩
  · have ht : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    refine ⟨(μ.real E)⁻¹ • ∫ s in E, g s ∂μ,?_,(smul_inv_smul₀ he _).symm⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_comm]
    exact h

theorem flag_integral (μ : Measure S) [IsFiniteMeasure μ] (hp : Measurable p)
    (hb : MeasurableSet B) (hg : Measurable g) (hg' : ∀ s, ‖g s‖ ≤ M)
    (hv : Measurable v) (hv' : ∀ x, ‖v x‖ ≤ M) {c : ℂ}
    (hin : ∀ x ∈ B, v x = c) (hout : ∀ s, p s ∉ B → g s = v (p s)) :
    (∫ s, g s ∂μ) - (∫ x, v x ∂μ.map p) =
      (∫ s in p ⁻¹' B, g s ∂μ) - μ.real (p ⁻¹' B) • c := by
  have h1 := bounded_integral μ hg hg'
  have h2 := bounded_integral μ (hv.comp hp) (fun s => hv' (p s))
  change Integrable (fun s => v (p s)) μ at h2
  have h3 : (fun s => g s - v (p s)) = (p ⁻¹' B).indicator (fun s => g s - c) := by
    funext s
    by_cases hs : p s ∈ B
    · simp [hs,hin _ hs]
    · simp [hs,hout _ hs]
  rw [integral_map hp.aemeasurable hv.aestronglyMeasurable,← integral_sub h1 h2]
  change (∫ s, g s - v (p s) ∂μ) = _
  rw [h3,integral_indicator (hp hb),integral_sub h1.integrableOn (integrable_const c),
    setIntegral_const]

theorem extend_good (μ : Measure S) [IsFiniteMeasure μ] (hp : Measurable p)
    (hb : MeasurableSet B) (hg : Measurable g) (hg' : ∀ s, ‖g s‖ ≤ M)
    (hv : Measurable v) (hv' : ∀ x, ‖v x‖ ≤ M) (hm : 0 ≤ M)
    (h : ∀ s, p s ∉ B → g s = v (p s)) :
    ∃ w : X → ℂ, Measurable w ∧ (∀ x, ‖w x‖ ≤ M) ∧
      (∫ s, g s ∂μ) = (∫ x, w x ∂μ.map p) ∧
      ∀ ν : Measure S, IsFiniteMeasure ν →
        ‖(∫ s, g s ∂ν) - ∫ x, w x ∂ν.map p‖ ≤ M * (2 * (ν.map p).real B) := by
  classical
  obtain ⟨c,hc,hc'⟩ := flag_average μ (p ⁻¹' B) hm hg'
  let w := B.piecewise (fun _ => c) v
  have hw : Measurable w := measurable_const.piecewise hb hv
  have hw' : ∀ x, ‖w x‖ ≤ M := fun x => by
    by_cases hx : x ∈ B
    · simpa [w,hx] using hc
    · simpa [w,hx] using hv' x
  have hi : ∀ x ∈ B, w x = c := fun x hx => by simp [w,hx]
  have ho : ∀ s, p s ∉ B → g s = w (p s) := fun s hs => by simpa [w,hs] using h s hs
  refine ⟨w,hw,hw',sub_eq_zero.mp ?_,?_⟩
  · rw [flag_integral μ hp hb hg hg' hw hw' hi ho,hc',sub_self]
  · intro ν hν
    rw [flag_integral ν hp hb hg hg' hw hw' hi ho]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_setIntegral_le_of_norm_le_const
      (measure_lt_top ν (p ⁻¹' B)) (fun s _ => hg' s)
    have h2 : ‖ν.real (p ⁻¹' B) • c‖ ≤ M * ν.real (p ⁻¹' B) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,mul_comm]
      exact mul_le_mul_of_nonneg_right hc measureReal_nonneg
    refine (add_le_add h1 h2).trans ?_
    rw [measureReal_def,measureReal_def,Measure.map_apply hp hb,two_mul,mul_add]

#print axioms XuGap.Forward.flag_average
#print axioms XuGap.Forward.flag_integral
#print axioms XuGap.Forward.extend_good

end XuGap.Forward
