import XuGap.ActualU1FiniteWellDefined
import XuGap.ActualU1ResidualStageDec30
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Ordered sources on the compact link space. The sign series is eliminated
by spectral calculus on the whole support before taking a single integral. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

theorem finite_coefficient (r : FixedRegulator) (m : ℝ) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    expectation r.beta m k f =
      (∫ U, (gaugeDensity r.beta U : ℂ) *
        expandedWord (slotCount r.geometry.n) k (orderedMatrix (majoranaMatrix U m))
          (fun j i => f U j ((slotOrder r.geometry.n).symm i)) ∂linkMeasure r.geometry.n) /
      (∫ U, (gaugeDensity r.beta U : ℂ) *
        expandedWord (slotCount r.geometry.n) 0 (orderedMatrix (majoranaMatrix U m))
          (fun j => Fin.elim0 j) ∂linkMeasure r.geometry.n) := by
  simp only [expectation,numerator,denominator,fieldWord,vacuum,pfaffianOrdered,
    ordered_eq_expanded]

theorem spectral_kernel (r : FixedRegulator) (m : ℝ) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) :
    (∀ i : r.slots, (1/4:ℝ) ≤ ((actual_wilson_hermitian U).eigenvalues i)^2) ∧
    Summable (fun j : ℕ => (signCoeff j : ℂ) • (slack (wilsonH U))^j) ∧
    majoranaMatrix U m =
      charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) •
        (1 + chir * ActualU1PolaritySpectralU01.spec
          (actual_wilson_hermitian U).eigenvectorUnitary.val
          (fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then 1 else -1)))) := by
  refine ⟨actualU1_admitted_gap r U h, actualU1_admitted_sign_series r U h, ?_⟩
  rw [majoranaMatrix,massive,← fixed_massless_literal r U,
    actualU1_admitted_halfOverlap_spectral r U h]

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]

theorem varying_gauge_weight {β : X → ℝ} (hb : Continuous β) :
    Continuous (fun p : X × Config n => gaugeDensity (β p.1) p.2) := by
  unfold gaugeDensity
  refine continuous_finset_prod _ (fun x _ => continuous_finset_prod _ (fun μ _ =>
    continuous_finset_prod _ (fun ν _ => ?_)))
  by_cases h : μ < ν
  · simp only [if_pos h, plaquetteWeight]
    have hp := (plaquette_continuous (n := n) x μ ν).comp
      (continuous_snd (X := X) (Y := Config n))
    exact (Real.continuous_exp.comp (((hb.comp continuous_fst).div_const _).mul
      (traceReal_continuous.comp hp))).mul (collar_continuous.comp hp)
  · simp only [if_neg h]
    exact continuous_const

theorem varying_kernel {m : X → ℝ} (hm : Continuous m) :
    Continuous (fun p : X × Config n => majoranaExtension p.2 (m p.1)) := by
  unfold majoranaExtension
  exact continuous_const.mul (((Complex.continuous_ofReal.comp (hm.comp continuous_fst)).smul
    continuous_const).add ((Complex.continuous_ofReal.comp
    (continuous_const.sub (hm.comp continuous_fst))).smul
    (continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp (wilsonH_continuous.comp continuous_snd)))))))

theorem varying_density {β m : X → ℝ} (hb : Continuous β) (hm : Continuous m) (k : ℕ)
    {f : X → Config n → Fin k → Slot n → ℂ} (hf : Continuous f.uncurry) :
    Continuous (fun p : X × Config n =>
      (gaugeDensity (β p.1) p.2 : ℂ) * fieldWord p.2 (m p.1) k (f p.1 p.2)) := by
  let A := fun p : X × Config n => orderedMatrix (majoranaExtension p.2 (m p.1))
  let F := fun p : X × Config n => fun j i => f p.1 p.2 j ((slotOrder n).symm i)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp (varying_kernel hm))
  have hF : Continuous F := by
    exact continuous_pi fun j => continuous_pi fun i =>
      (continuous_apply _).comp ((continuous_apply _).comp hf)
  have e : (fun p : X × Config n =>
        (gaugeDensity (β p.1) p.2 : ℂ) * fieldWord p.2 (m p.1) k (f p.1 p.2)) =
      fun p => (gaugeDensity (β p.1) p.2 : ℂ) * orderedWord (slotCount n) k (A p) (F p) := by
    funext p
    by_cases h : gaugeDensity (β p.1) p.2 = 0
    · simp [h]
    · simp only [A,F,fieldWord,majoranaExtension_eq_actual (β p.1) (m p.1) p.2
        (actual_slack_admitted _ _ h)]
  rw [e]
  exact (Complex.continuous_ofReal.comp (varying_gauge_weight hb)).mul
    (orderedWord_continuous _ _ _ _ hA hF)

variable [FirstCountableTopology X] [LocallyCompactSpace X]

theorem varying_numerator {β m : X → ℝ} (hb : Continuous β) (hm : Continuous m) (k : ℕ)
    {f : X → Config n → Fin k → Slot n → ℂ} (hf : Continuous f.uncurry) :
    Continuous (fun t => numerator (β t) (m t) k (f t)) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have h : Continuous (Function.uncurry (fun t => fun U : Config n =>
      (gaugeDensity (β t) U : ℂ) * fieldWord U (m t) k (f t U))) :=
    varying_density hb hm k hf
  simpa only [Measure.restrict_univ,numerator] using
    continuous_parametric_integral_of_continuous (μ := linkMeasure n) h isCompact_univ

theorem varying_denominator (d : Geometry) {β m : X → ℝ} (hb : Continuous β) (hm : Continuous m) :
    Continuous (fun t => denominator (n := d.n) (β t) (m t)) := by
  simpa only [numerator_empty] using varying_numerator hb hm 0
    (f := fun _ (_ : Config d.n) j => Fin.elim0 j) continuous_const

end XuGap.Su2Construction
end
