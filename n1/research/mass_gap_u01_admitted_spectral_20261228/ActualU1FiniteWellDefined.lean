import XuGap.ActualU1FiniteInput
import XuGap.ActualU1AdmittedPolarityU01
import XuGap.ActualU1SourceWellDefinedU01
import XuGap.ActualU1PolaritySpectralU01
namespace XuGap
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01 
open ActualU1SourceWellDefinedU01 ActualU1GaugeContinuityU01 ActualMicroscopicRowsU01

theorem actualU1_admitted_sign_series (r:ActualU1FiniteRegulator) (U:r.gaugeConfig)
    (h:gaugeDensity r.beta U≠0) :
    Summable (fun k:ℕ=>(signCoeff k:ℂ) • (slack (wilsonH U))^k) :=
  actual_series_summable r.beta U h

theorem actualU1_admitted_gap (r:ActualU1FiniteRegulator) (U:r.gaugeConfig)
    (h:gaugeDensity r.beta U≠0) (i:r.slots) :
    (1/4:ℝ)≤((actual_wilson_hermitian U).eigenvalues i)^2 :=
  actual_wilson_gap r.beta U h i

/-- The exact previously published finite-stage D is the half-overlap of
the true spectral sign on the original nonzero gauge weight support. -/
theorem actualU1_admitted_halfOverlap_spectral (r:ActualU1FiniteRegulator)
    (U:r.gaugeConfig) (h:gaugeDensity r.beta U≠0) :
    r.actualD U=(1/2:ℂ) • (1+chir*ActualU1PolaritySpectralU01.spec
      (actual_wilson_hermitian U).eigenvectorUnitary.val
      (fun i=>if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1)) := by
  rw [fixed_massless_literal,overlap,
    ActualU1PolaritySpectralU01.actual_polarity_is_spectral_sign r.beta U h]

/-- Actual massless vacuum denominator has an integrable integrand. Nonzero
normalization and rank positivity are separate U02 obligations. -/
theorem actualU1_vacuum_integrable (r:ActualU1FiniteRegulator) :
    Integrable (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning)
      (linkMeasure r.geometry.n) := by
  simpa only [fieldWord_empty] using
    actual_weighted_word_integrable r.beta masslessTuning 0
      (fun (_:r.gaugeConfig) (j:Fin 0)=>Fin.elim0 j) continuous_const
      (fun U h=>actual_slack_admitted r.beta U h)

theorem actualU1_numerator_integrable (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r) (h:Continuous q.rows) :
    Integrable (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*
      fieldWord U masslessTuning q.degree (q.rows U)) (linkMeasure r.geometry.n) :=
  actual_weighted_word_integrable r.beta masslessTuning q.degree q.rows h
    (fun U hU=>actual_slack_admitted r.beta U hU)

/-- Supports gauge-dependent physical requests having a continuous representative
on the actual nonzero collar, including the native overlap equation rows. -/
theorem actualU1_numerator_integrable_on_support (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r) (f':r.gaugeConfig → Fin q.degree → r.slots → ℂ)
    (hf':Continuous f') (he:∀ U:r.gaugeConfig, gaugeDensity r.beta U≠0 → q.rows U=f' U) :
    Integrable (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*
      fieldWord U masslessTuning q.degree (q.rows U)) (linkMeasure r.geometry.n) :=
  actual_weighted_word_integrable_on_support r.beta masslessTuning q.degree q.rows f' hf' he
    (fun U hU=>actual_slack_admitted r.beta U hU)

theorem actual_edge_continuous {n:ℕ} [NeZero n] (x:Site n) (s:Step) :
    Continuous (fun U:Config n=>edge U x s) := by
  unfold edge
  split
  · exact fundamental_continuous.comp (continuous_apply (x,s.1))
  · exact (fundamental_continuous.comp (continuous_apply (retreat x s.1,s.1))).matrix_conjTranspose

theorem actual_holonomy_continuous {n:ℕ} [NeZero n] (x:Site n) (ss:List Step) :
    Continuous (fun U:Config n=>holonomy U x ss) := by
  induction ss generalizing x with
  | nil => exact continuous_const
  | cons s ss ih => exact (actual_edge_continuous x s).mul (ih (move x s))

theorem actual_clover_continuous {n:ℕ} [NeZero n] (x:Site n) (ρ σ:Fin 4) :
    Continuous (fun U:Config n=>clover U x ρ σ) := by
  unfold clover
  apply continuous_const.smul
  apply continuous_finset_sum
  intro p _
  exact (actual_holonomy_continuous x _).sub (actual_holonomy_continuous x _).matrix_conjTranspose

theorem actual_curvatureSpin_continuous {n:ℕ} [NeZero n] (x:Site n) (a:Fin 3) :
    Continuous (fun U:Config n=>curvatureSpin U x a) := by
  unfold curvatureSpin curvatureCoord
  apply continuous_const.smul
  apply continuous_finset_sum
  intro ρ _
  apply continuous_finset_sum
  intro σ _
  apply Continuous.smul _ continuous_const
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    (traceReal_continuous.comp (continuous_const.mul (actual_clover_continuous x ρ σ))))

theorem actual_supercurrentRow_continuous {n:ℕ} [NeZero n] (x:Site n) (μ α:Fin 4) :
    Continuous (fun U:Config n=>supercurrentRow U x μ α) := by
  apply continuous_pi
  intro i
  unfold supercurrentRow
  split
  · exact (continuous_apply _).comp ((continuous_apply _).comp
      ((actual_curvatureSpin_continuous x i.2.2).mul continuous_const))
  · exact continuous_const

theorem actual_curvatureTraceRow_continuous {n:ℕ} [NeZero n] (x:Site n) (α:Fin 4) :
    Continuous (fun U:Config n=>curvatureTraceRow U x α) := by
  apply continuous_pi
  intro i
  unfold curvatureTraceRow
  split
  · exact (continuous_apply _).comp ((continuous_apply _).comp
      (actual_curvatureSpin_continuous x i.2.2))
  · exact continuous_const

def actualEquationExtension (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) (f:r.slots → ℂ) :
    r.slots → ℂ := fun i=>((r.spacing*Real.sqrt r.spacing:ℝ):ℂ) *
      ∑ j:r.slots, f j * (((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))):Op r.geometry.n) j i

theorem actualEquationExtension_continuous (r:ActualU1FiniteRegulator) (f:r.slots → ℂ) :
    Continuous (fun U=>actualEquationExtension r U f) := by
  apply continuous_pi
  intro i
  unfold actualEquationExtension
  apply continuous_const.mul
  apply continuous_finset_sum
  intro j _
  apply continuous_const.mul
  have hM : Continuous (fun U:r.gaugeConfig =>
      (((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))):Op r.geometry.n)) :=
    continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous)))
  exact (continuous_apply i).comp ((continuous_apply j).comp hM)

theorem actualEquationExtension_eq (r:ActualU1FiniteRegulator) (U:r.gaugeConfig)
    (f:r.slots → ℂ) (h:gaugeDensity r.beta U≠0) :
    actualEquationExtension r U f=r.physicalEquationRow U f := by
  unfold actualEquationExtension FixedRegulator.physicalEquationRow equationRow
  rw [massive_zero]
  simp only [overlap,polarityExtension_eq_actual r.beta U (actual_slack_admitted r.beta U h)]
/-- Finite mixed native sources may take different continuous representatives
for each ordered row. The original word and denominator are unchanged. -/
theorem actualU1_numerator_integrable_of_row_representatives (r:ActualU1FiniteRegulator)
    (q:ActualU1FiniteSourceRequest r)
    (h:∀ j:Fin q.degree, ∃ f:r.gaugeConfig → r.slots → ℂ, Continuous f ∧
      ∀ U:r.gaugeConfig, gaugeDensity r.beta U≠0 → q.rows U j=f U) :
    Integrable (fun U:r.gaugeConfig=>(gaugeDensity r.beta U:ℂ)*
      fieldWord U masslessTuning q.degree (q.rows U)) (linkMeasure r.geometry.n) := by
  choose f hf he using h
  apply actualU1_numerator_integrable_on_support r q (fun U j=>f j U)
  · exact continuous_pi hf
  · intro U hU
    funext j
    exact he j U hU

#print axioms actualU1_numerator_integrable_of_row_representatives
#print axioms actualU1_admitted_halfOverlap_spectral
#print axioms actualU1_admitted_sign_series
#print axioms actualU1_admitted_gap
#print axioms actualU1_vacuum_integrable
#print axioms actualU1_numerator_integrable
#print axioms actualU1_numerator_integrable_on_support
#print axioms actual_supercurrentRow_continuous
#print axioms actual_curvatureTraceRow_continuous
#print axioms actualEquationExtension_continuous
#print axioms actualEquationExtension_eq
end
end XuGap

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.actual_clover_continuous
#print axioms XuGap.actual_curvatureSpin_continuous
#print axioms XuGap.actual_edge_continuous
#print axioms XuGap.actual_holonomy_continuous
