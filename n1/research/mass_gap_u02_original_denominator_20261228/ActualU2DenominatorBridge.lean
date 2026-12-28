import XuGap.ActualU2VacuumSign
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace XuGap.ActualU2DenominatorBridge
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2GaugeMass
open ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
variable {n:ℕ} [NeZero n]

theorem actual_vacuum_weighted_continuous (β:ℝ) :
    Continuous (fun U:Config n => (gaugeDensity β U:ℂ)*vacuum U 0) := by
  have hf : Continuous (fun (_:Config n) (j:Fin 0)=>Fin.elim0 j : Config n→Fin 0→Slot n→ℂ) := continuous_const
  simpa [fieldWord_empty] using actual_weighted_word_continuous β 0 0 (fun (_:Config n) (j:Fin 0)=>Fin.elim0 j) hf (actual_slack_admitted β)

/-- The literal original massless denominator follows from the exact native
reference orientation and a single identity-link nonzero vacuum point.
No volume-uniform lower bound is presumed. -/
theorem denominator_positive_of_original_reference (β:ℝ)
    (hc:0<(pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n)))).re)
    (hflat:vacuum (identityConfig n) 0≠0) : 0<(denominator (n:=n) β 0).re := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link n, Measure.IsOpenPosMeasure gaugeHaar := fun _=>hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  let F : Config n→ℂ := fun U=>(gaugeDensity β U:ℂ)*vacuum U 0
  have hFc : Continuous F := actual_vacuum_weighted_continuous β
  have hFi : Integrable F (linkMeasure n) := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let f : Config n→ℝ := fun U=>(F U).re
  have hfc : Continuous f := Complex.continuous_re.comp hFc
  have hfi : Integrable f (linkMeasure n) := Complex.reCLM.integrable_comp hFi
  have hfn : 0≤f := by
    intro U
    change 0<=(↑(gaugeDensity β U)*vacuum U 0).re
    rw [Complex.re_ofReal_mul]
    rcases eq_or_ne (gaugeDensity β U) 0 with h0|h0
    · simp [h0]
    · have hh := vacuum_massless_nonnegative_of_orientation β U h0 hc
      exact mul_nonneg (gauge_density_nonnegative β U) (hh.elim le_of_lt (fun h=>h.ge))
  have hg : 0<gaugeDensity β (identityConfig n) := identity_gauge_positive β
  have hp : 0<(vacuum (identityConfig n) 0).re := by
    rcases vacuum_massless_nonnegative_of_orientation β (identityConfig n) hg.ne' hc with hh|hh
    · exact hh
    · exfalso
      apply hflat
      apply Complex.ext
      · exact hh
      · exact vacuum_im_zero β (identityConfig n) hg.ne' 0
  have hf0 : f (identityConfig n)≠0 := by
    change (↑(gaugeDensity β (identityConfig n))*vacuum (identityConfig n) 0).re≠0
    rw [Complex.re_ofReal_mul]
    exact (mul_pos hg hp).ne'
  have hI : 0<∫ U,f U ∂linkMeasure n := integral_pos_of_integrable_nonneg_nonzero hfc hfi hfn hf0
  unfold denominator
  change 0<(∫ U,F U ∂linkMeasure n).re
  change 0<Complex.reCLM (∫ U,F U ∂linkMeasure n)
  rw [←Complex.reCLM.integral_comp_comm hFi]
  exact hI

#print axioms actual_vacuum_weighted_continuous
#print axioms denominator_positive_of_original_reference
end
end XuGap.ActualU2DenominatorBridge
