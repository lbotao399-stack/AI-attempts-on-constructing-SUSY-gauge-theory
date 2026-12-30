import Paper.Target
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Paper.TargetSchwingerAux
open MeasureTheory Matrix
open scoped SchwartzMap
noncomputable section

/-- The actual strict Euclidean time order is contained in the target primitive tube. -/
theorem euclidean_mem_tube_of_timeOrdered {k : ℕ} (f : 𝓢(Fin k → Space,ℂ))
    (hf : TimeOrdered f) {y : Fin k → Space} (hy : y ∈ tsupport f) :
    euclidean y ∈ tube k := by
  intro i j hij
  have ht : y j 3 < y i 3 := hf.2 hy i j hij
  have hn : y j 3 - y i 3 < 0 := sub_neg.mpr ht
  have hs (μ : Fin 4) :
      (euclidean y i μ - euclidean y j μ).im =
        if μ = 3 then y j 3 - y i 3 else 0 := by
    by_cases hm : μ = 3
    · subst μ
      simp [euclidean, Complex.mul_im]
      ring
    · simp [euclidean, hm, Complex.sub_im]
  constructor
  · simpa [hs] using hn
  · simp [lorentzForm, hs, metric]
    exact ne_of_lt hn

lemma euclidean_continuous {k : ℕ} : Continuous (euclidean (k:=k)) := by
  unfold euclidean
  apply continuous_pi
  intro j
  apply continuous_pi
  intro μ
  split_ifs
  · fun_prop
  · fun_prop

/-- For an analytic target continuation, its Schwinger integrand is absolutely integrable
    against every actual compact strict-time joint Schwartz test. No measurability outside
    the tube is required: the test vanishes there. -/
theorem schwinger_integrable_of_analytic (T : QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)) (hf : TimeOrdered f)
    (ha : DifferentiableOn ℂ (T.continued l) (tube k)) :
    Integrable (fun y : Fin k → Space => f y * (∏ j, timeFactor (l j)) * T.continued l (euclidean y)) := by
  have hc : ContinuousOn (fun y : Fin k → Space => T.continued l (euclidean y)) (tsupport f) :=
    ha.continuousOn.comp euclidean_continuous.continuousOn
      (fun y hy => euclidean_mem_tube_of_timeOrdered f hf hy)
  have hf' : ContinuousOn (fun y : Fin k → Space => f y * (∏ j, timeFactor (l j))) (tsupport f) :=
    f.continuous.continuousOn.mul continuousOn_const
  have hi : IntegrableOn (fun y : Fin k → Space => f y * (∏ j, timeFactor (l j)) * T.continued l (euclidean y)) (tsupport f) :=
    (hf'.mul hc).integrableOn_compact hf.1
  apply hi.integrable_of_forall_notMem_eq_zero
  intro y hy
  have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [hz]

/-- Sector Schwinger integrability requires no measurable structure on QuantumTheory itself:
    an almost-everywhere equal bounded measurable Euclidean coordinate suffices. -/
theorem sector_integrable_of_bounded_coordinate {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] (T : S → QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)) (w : S → ℂ) (M : ℝ)
    (hw : AEStronglyMeasurable w P) (hb : ∀ᵐ s ∂P, ‖w s‖ ≤ M)
    (he : (fun s => (T s).schwinger l f) =ᵐ[P] w) :
    Integrable (fun s => (T s).schwinger l f) P := by
  have hm : Integrable (fun _ : S => M) P := integrable_const M
  exact (hm.mono' hw hb).congr he.symm

#print axioms euclidean_mem_tube_of_timeOrdered
#print axioms schwinger_integrable_of_analytic
#print axioms sector_integrable_of_bounded_coordinate
end
end Paper.TargetSchwingerAux
