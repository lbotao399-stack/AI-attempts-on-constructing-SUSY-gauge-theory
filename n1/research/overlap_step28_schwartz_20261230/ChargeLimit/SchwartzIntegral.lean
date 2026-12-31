import SchwartzKernel.Integral

/-! Existence of an integral in Schwartz space, by an integrable
majorant for each weighted derivative. The differentiation argument
adapts SchwartzKernel.Integral to prove smoothness of the pointwise
integral *before* a Schwartz-valued result is available. -/
noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap ContDiff
namespace ChargeLimit

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace A] {μ : Measure A} {F : A → 𝓢(V,ℂ)}

structure IntegrableTests (F : A → 𝓢(V,ℂ)) (μ : Measure A) : Prop where
  measurable : ∀ n x, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (F t) x) μ
  majorant : ∀ k n : ℕ, ∃ b : A → ℝ, Integrable b μ ∧
    ∀ t x, ‖x‖^k * ‖iteratedFDeriv ℝ n (F t) x‖ ≤ b t

namespace IntegrableTests
variable (h : IntegrableTests F μ)
include h

lemma integral_jet (n : ℕ) (x : V) :
    Integrable (fun t => iteratedFDeriv ℝ n (F t) x) μ := by
  obtain ⟨b,hb,hb'⟩ := h.majorant 0 n
  exact hb.mono' (h.measurable n x)
    (Eventually.of_forall fun t => by simpa only [pow_zero,one_mul] using hb' t x)

lemma derivative (n : ℕ) (x : V) :
    HasFDerivAt (fun x => ∫ t, iteratedFDeriv ℝ n (F t) x ∂μ)
      (∫ t, fderiv ℝ (iteratedFDeriv ℝ n (F t)) x ∂μ) x := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ
  have s (f : 𝓢(V,ℂ)) (x : V) : fderiv ℝ (iteratedFDeriv ℝ n f) x =
      e (iteratedFDeriv ℝ (n + 1) f x) := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (e.apply_symm_apply _).symm
  obtain ⟨b,hb,hb'⟩ := h.majorant 0 (n+1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => iteratedFDeriv ℝ n (F t) x)
    (F' := fun x t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) x)
    (bound := b) univ_mem (Eventually.of_forall (h.measurable n)) (h.integral_jet n x)
    ?_ ?_ hb ?_
  · simp_rw [s]
    exact e.continuous.comp_aestronglyMeasurable (h.measurable (n+1) x)
  · exact Eventually.of_forall fun t y _ => by
      rw [s,LinearIsometryEquiv.norm_map]
      simpa only [pow_zero,one_mul] using hb' t y
  · exact Eventually.of_forall fun t y _ =>
      (((F t).smooth ⊤).differentiable_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt

theorem jets (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ t, F t x ∂μ) =
      fun x => ∫ t, iteratedFDeriv ℝ n (F t) x ∂μ := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    funext x
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [ih, (h.derivative n x).fderiv]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => V) ℂ).symm.toLinearIsometry.integral_comp_comm _).symm

def integral (h : IntegrableTests F μ) : 𝓢(V,ℂ) where
  toFun x := ∫ t, F t x ∂μ
  smooth' := by
    refine contDiff_of_differentiable_iteratedFDeriv fun n _ => ?_
    rw [h.jets]
    exact fun x => (h.derivative n x).differentiableAt
  decay' k n := by
    obtain ⟨b,hb,hb'⟩ := h.majorant k n
    refine ⟨∫ t, b t ∂μ,fun x => ?_⟩
    rw [h.jets]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((h.integral_jet n x).norm.const_mul _) hb (fun t => hb' t x)

lemma integral_apply (x : V) : h.integral x = ∫ t, F t x ∂μ := rfl

end IntegrableTests
end ChargeLimit
