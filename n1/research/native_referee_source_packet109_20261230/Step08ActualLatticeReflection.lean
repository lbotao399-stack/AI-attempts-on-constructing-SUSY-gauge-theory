import Step08ActualWilsonWeightReflection
import Step08ActualReflectionGrassmann
namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
variable {N : ℕ+}

/-- Actual translated fine reflection is a measurable equivalence, with itself
as inverse. The probability Haar equality is the separate native theorem. -/
def doubledReflectGaugeMeasurableEquiv (cut : Lattice N) (μ : Fin 4) :
    GaugeField (N*2) ≃ᵐ GaugeField (N*2) where
  toEquiv :=
    ⟨doubledReflectGauge cut μ,doubledReflectGauge cut μ,
      doubledReflectGauge_involutive cut μ,doubledReflectGauge_involutive cut μ⟩
  measurable_toFun := (actual_doubled_reflect_Haar cut μ).measurable
  measurable_invFun := (actual_doubled_reflect_Haar cut μ).measurable

/-- Exact common finite weighted source integral. The same true Haar law and
same Wilson scalar are used in both readings, and the zero-weight complement
does not require any inverse or regularity extension. -/
theorem actual_weighted_reflection_integral (cut : Lattice N) (μ : Fin 4) (w : Weight N)
    (hw : ∀ U, w.density (doubledReflectGauge cut μ U)=w.density U)
    (K : GaugeField N → Grassmann N → ℂ)
    (hk : ∀ U, Regular U → ∀ A,
      K (reflectGauge cut μ U) (subst (reflectionSourceFrame cut μ) A)=K U A)
    (O : GaugeField (N*2) → Grassmann N) :
    (∫ U, (w.density U : ℂ)*K (fermionLinks U)
      (subst (reflectionSourceFrame cut μ) (O (doubledReflectGauge cut μ U)))
        ∂gaugeMeasure (N*2)) =
      ∫ U, (w.density U : ℂ)*K (fermionLinks U) (O U) ∂gaugeMeasure (N*2) := by
  let F : GaugeField (N*2) → ℂ := fun U => (w.density U : ℂ)*K (fermionLinks U)
      (subst (reflectionSourceFrame cut μ) (O (doubledReflectGauge cut μ U)))
  have hmp := actual_doubled_reflect_Haar cut μ
  have hemb : MeasurableEmbedding (doubledReflectGauge cut μ) :=
    (doubledReflectGaugeMeasurableEquiv cut μ).measurableEmbedding
  calc
    _ = ∫ U, F (doubledReflectGauge cut μ U) ∂gaugeMeasure (N*2) :=
      (hmp.integral_comp hemb F).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro U
      dsimp only [F]
      rw [hw,doubledReflectGauge_involutive cut μ U]
      by_cases h : w.density U=0
      · simp [h]
      · rw [actual_fermionLinks_doubled_reflection,hk _ (w.regular U h)]

/-- The literal target's full undivided normalized-Haar Wilson exterior
integral is invariant under the actual linear reflection of fine links and
spin source. No nonzero physical partition hypothesis. -/
theorem actual_latticeIntegral_linear_reflection (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β c
      (fun U => subst (reflectionSourceFrame (opposite N) μ) (O (doubledReflectGauge (opposite N) μ U))) =
      latticeIntegral β c O := by
  let w := wilsonFamily N β hc
  have hw : ∀ U, w.density (doubledReflectGauge (opposite N) μ U)=w.density U :=
    actual_doubled_wilsonWeight_reflection (opposite N) μ β hc
  exact actual_weighted_reflection_integral (opposite N) μ w hw
    (fun U A => berezinOn (gaussianOn (onSpin chargeConj*overlap (opposite N) U)*A))
    (fun U hU A => actual_reflection_centered_berezin (opposite N) μ U hU A) O

/-- Literal normalized finite expectation follows from its numerator identity
without adding a physical denominator claim. -/
theorem actual_expectation_linear_reflection (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : GaugeField (N*2) → Grassmann N) :
    expectation β c
      (fun U => subst (reflectionSourceFrame (opposite N) μ) (O (doubledReflectGauge (opposite N) μ U))) =
      expectation β c O := by
  unfold expectation
  rw [actual_latticeIntegral_linear_reflection μ β hc O]

/-- Same true law for the literal doubled negative contact σ-source theory,
not a replacement of the center/contact chart by a positive-noise block. -/
theorem actual_original_contact_linear_reflection (cut : Lattice N) (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : GaugeField (N*2) → Grassmann N) :
    (original cut (wilsonFamily N β hc)).value
      (fun U => subst (reflectionSourceFrame cut μ) (O (doubledReflectGauge cut μ U))) =
      (original cut (wilsonFamily N β hc)).value O := by
  let w := wilsonFamily N β hc
  have hw : ∀ U, w.density (doubledReflectGauge cut μ U)=w.density U :=
    actual_doubled_wilsonWeight_reflection cut μ β hc
  exact actual_weighted_reflection_integral cut μ w hw
    (fun U A => fiber cut U A)
    (fun U hU A => actual_reflection_contact_fiber cut μ U hU A) O

#print axioms actual_weighted_reflection_integral
#print axioms actual_latticeIntegral_linear_reflection
#print axioms actual_expectation_linear_reflection
#print axioms actual_original_contact_linear_reflection
end
end Paper
