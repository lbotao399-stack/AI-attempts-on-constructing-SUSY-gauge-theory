import Su2Construction.Definitions
import Su2Construction.Truncation
import Su2Construction.Normalization

/-! Remove the auxiliary sign polynomial at a fixed physical lattice.
All rows may depend on the gauge field. In particular they need only
admit continuous representatives on the support of the actual weight. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

variable (r : FixedRegulator) (m : ℝ) {k : ℕ}

theorem extended_density {F : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hF : Continuous F) :
    Continuous (fun p : ℕ∞ × r.gaugeConfig => (gaugeDensity r.beta p.2 : ℂ) *
      orderedWord (slotCount r.geometry.n) k
        (orderedMatrix (extendedKernel p.1 p.2 m)) (orderRows (F p.2))) := by
  apply (Complex.continuous_ofReal.comp
    ((gaugeDensity_continuous r.beta).comp continuous_snd)).mul
  apply orderedWord_continuous
  · apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp (extendedKernel_continuous m))
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (continuous_apply ((slotOrder r.geometry.n).symm i)).comp
      ((continuous_apply j).comp (hF.comp (continuous_snd (X := ℕ∞))))

theorem integrate_cutoff {T : ℕ∞ → r.gaugeConfig → ℂ}
    (hc : Continuous (Function.uncurry T)) :
    (∀ L : ℕ, Integrable (T L) (linkMeasure r.geometry.n)) ∧
      Tendsto (fun L : ℕ => ∫ U, T L U ∂linkMeasure r.geometry.n) atTop
        (𝓝 (∫ U, T ⊤ U ∂linkMeasure r.geometry.n)) := by
  letI := links_probability r.geometry.n
  letI := cutoff_countable
  constructor
  · intro L
    have cp : Continuous (fun U : r.gaugeConfig => ((L : ℕ∞),U)) :=
      continuous_const.prodMk continuous_id
    have h := hc.comp cp
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have c := continuous_parametric_integral_of_continuous
      (μ := linkMeasure r.geometry.n) hc isCompact_univ
    simpa only [Function.comp_def, Measure.restrict_univ] using
      (c.tendsto ⊤).comp cutoff_limit

theorem remove_polynomial {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    (∀ L : ℕ, Integrable (fun U => (gaugeDensity r.beta U : ℂ) *
      orderedWord (slotCount r.geometry.n) k (orderedMatrix (partialKernel L U m))
        (orderRows (f U))) (linkMeasure r.geometry.n)) ∧
    Tendsto (fun L => partialNumerator r m L f) atTop (𝓝 (numerator r.beta m k f)) := by
  obtain ⟨F,hF,h⟩ := hf
  let T := fun L : ℕ∞ => fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) *
    orderedWord (slotCount r.geometry.n) k
      (orderedMatrix (extendedKernel L U m)) (orderRows (F U))
  have hc : Continuous (Function.uncurry T) := extended_density r m hF
  have atL (L : ℕ) : T L = fun U => (gaugeDensity r.beta U : ℂ) *
      orderedWord (slotCount r.geometry.n) k (orderedMatrix (partialKernel L U m))
        (orderRows (f U)) := by
    funext U
    by_cases hU : gaugeDensity r.beta U = 0
    · simp [T,hU]
    · simp only [T,extendedKernel_nat r.beta m U hU, h U hU]
  have atInf : T ⊤ = fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U) := by
    funext U
    by_cases hU : gaugeDensity r.beta U = 0
    · simp [T,hU]
    · simp only [T,extendedKernel_top r.beta m U hU, h U hU,fieldWord]
      rfl
  have ht := integrate_cutoff r hc
  simp only [atL,atInf] at ht
  exact ht

theorem remove_before_division (hm : 0 ≤ m) {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    (∀ᶠ L in atTop, partialNumerator r m L (k := 0) (fun _ j => Fin.elim0 j) ≠ 0) ∧
    Tendsto (fun L => partialNumerator r m L f /
      partialNumerator r m L (k := 0) (fun _ j => Fin.elim0 j)) atTop
        (𝓝 (expectation r.beta m k f)) := by
  have hd := (remove_polynomial r m (k := 0) (f := fun _ j => Fin.elim0 j)
    (continuous_covered r continuous_const)).2
  rw [numerator_empty] at hd
  have hn := denominator_ne r m hm
  exact ⟨hd.eventually_ne hn, (remove_polynomial r m hf).2.div hd hn⟩

end XuGap.Su2Construction
end
