import ChargeLimit.PushMean

/-! Differentiate any tame mark with tame first derivative along a coarse
edge. One global finite-volume bound works for every parameter on the orbit. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
variable {F G : GaugeField (N*2) → D}

omit [Module.Finite ℂ D] in
lemma along (h : ∀ U, Slope (fun t => F (flow r e a t U)) (G U))
    (φ : D →ₗ[ℂ] ℂ) (H : GaugeField (N*2)) (V : GaugeField N) (t : ℝ) :
    HasDerivAt (fun s => φ (F (fill r H (turn r e a s V))))
      (φ (G (fill r H (turn r e a t V)))) t := by
  have h' := h (fill r H (turn r e a t V)) φ
  have d : HasDerivAt (fun u => φ (F (flow r e a u (fill r H (turn r e a t V)))))
      (φ (G (fill r H (turn r e a t V)))) (t-t) := by rwa [sub_self]
  have k := d.comp_sub_const t t
  simpa only [← commute,← turn_add,sub_add_cancel] using k

theorem derivative (hf : Tame F) (hg : Tame G)
    (h : ∀ U, Slope (fun t => F (flow r e a t U)) (G U)) (V : GaugeField N) :
    Slope (fun t => mean F (turn r e a t V)) (mean G V) := by
  intro φ
  obtain ⟨_,C,hC⟩ := hg φ
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=gaugeMeasure (N*2)) (s:=Set.univ) (x₀:=(0:ℝ))
    (F:=fun t H => φ (F (fill r H (turn r e a t V))))
    (F':=fun t H => φ (G (fill r H (turn r e a t V))))
    (bound:=fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun t => ((on_section hf r _) φ).1.aestronglyMeasurable)
    (integrable_coeff (on_section hf r _) φ)
    ((on_section hg r _) φ).1.aestronglyMeasurable
    (Eventually.of_forall fun H t _ => hC _) (integrable_const C)
    (Eventually.of_forall fun H t _ => along h φ H V t)).2
  simp only [mean_coeff hf r,mean_coeff hg r]
  simpa only [turn_zero] using ht

end ChargeLimit.Push
