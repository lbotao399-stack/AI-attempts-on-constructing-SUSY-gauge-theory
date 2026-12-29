import XuGap.ActualU1SourceWellDefinedU01
import XuGap.ActualU1AdmittedPolarityU01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace XuGap
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01

structure ActualU1ResidualStage where
  reference : FixedRegulator
  rho : ℝ
  rho_nonneg : 0 ≤ rho
  mass_le_one : reference.spacing * rho ≤ 1

def ActualU1ResidualStage.mass (s : ActualU1ResidualStage) : ℝ :=
  s.reference.spacing * s.rho

def ActualU1ResidualStage.D (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) : Op s.reference.geometry.n :=
  massive U s.mass

def ActualU1ResidualStage.Z (s : ActualU1ResidualStage) : ℂ :=
  denominator (n:=s.reference.geometry.n) s.reference.beta s.mass

def ActualU1ResidualStage.num (s : ActualU1ResidualStage) (k : ℕ)
    (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ) : ℂ :=
  numerator s.reference.beta s.mass k f

def ActualU1ResidualStage.read (s : ActualU1ResidualStage) (k : ℕ)
    (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ) : ℂ :=
  s.num k f / s.Z

def ActualU1ResidualStage.eqRow (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (f : s.reference.slots → ℂ) :
    s.reference.slots → ℂ :=
  equationRow s.reference.spacing s.mass U f

def ActualU1ResidualStage.zeroRef (r : FixedRegulator) : ActualU1ResidualStage :=
  ⟨r, 0, le_rfl, by simp⟩

theorem residual_mass_nonneg (s : ActualU1ResidualStage) : 0 ≤ s.mass :=
  mul_nonneg s.reference.spacing_pos.le s.rho_nonneg

theorem residual_mass_pos (s : ActualU1ResidualStage) (h : 0<s.rho) :
    0 < s.mass :=
  mul_pos s.reference.spacing_pos h

theorem residual_physical_mass (s : ActualU1ResidualStage) :
    s.mass / s.reference.spacing = s.rho := by
  unfold ActualU1ResidualStage.mass
  field_simp [ne_of_gt s.reference.spacing_pos]

theorem residual_empty (s : ActualU1ResidualStage) :
    s.num 0 (fun _ j => Fin.elim0 j) = s.Z :=
  numerator_empty s.reference.beta s.mass

theorem residual_empty_read (s : ActualU1ResidualStage) (h : s.Z ≠ 0) :
    s.read 0 (fun _ j => Fin.elim0 j) = 1 := by
  unfold ActualU1ResidualStage.read
  rw [residual_empty,div_self h]

theorem residual_zero_read (r : FixedRegulator) (k : ℕ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    (ActualU1ResidualStage.zeroRef r).read k f = r.originalExpectation k f := by
  simp [ActualU1ResidualStage.zeroRef,ActualU1ResidualStage.read,
    ActualU1ResidualStage.num,ActualU1ResidualStage.Z,ActualU1ResidualStage.mass,
    FixedRegulator.originalExpectation,FixedRegulator.originalNumerator,
    FixedRegulator.originalDenominator,masslessTuning]

theorem residual_zero_eqRow (r : FixedRegulator) (U : r.gaugeConfig)
    (f : r.slots → ℂ) :
    (ActualU1ResidualStage.zeroRef r).eqRow U f = r.physicalEquationRow U f := by
  simp [ActualU1ResidualStage.zeroRef,ActualU1ResidualStage.eqRow,
    ActualU1ResidualStage.mass,FixedRegulator.physicalEquationRow,masslessTuning]

theorem residual_vacuum_integrable (s : ActualU1ResidualStage) :
    Integrable (fun U:s.reference.gaugeConfig=>(gaugeDensity s.reference.beta U:ℂ)*vacuum U s.mass)
      (linkMeasure s.reference.geometry.n) := by
  simpa only [fieldWord_empty] using
    actual_weighted_word_integrable s.reference.beta s.mass 0
      (fun (_:s.reference.gaugeConfig) (j:Fin 0)=>Fin.elim0 j) continuous_const
      (fun U h=>actual_slack_admitted s.reference.beta U h)

theorem residual_source_integrable (s:ActualU1ResidualStage) (k : ℕ)
    (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ) (h : Continuous f) :
    Integrable (fun U:s.reference.gaugeConfig=>(gaugeDensity s.reference.beta U:ℂ)*
      fieldWord U s.mass k (f U)) (linkMeasure s.reference.geometry.n) :=
  actual_weighted_word_integrable s.reference.beta s.mass k f h
    (fun U hU=>actual_slack_admitted s.reference.beta U hU)

variable {n:ℕ} [NeZero n]

theorem actual_weighted_residual_vacuum_continuous (β m:ℝ) :
    Continuous (fun U:Config n => (gaugeDensity β U:ℂ)*vacuum U m) := by
  have hf : Continuous (fun (_:Config n) (j:Fin 0)=>Fin.elim0 j : Config n→Fin 0→Slot n→ℂ) := continuous_const
  simpa [fieldWord_empty] using actual_weighted_word_continuous β m 0
    (fun (_:Config n) (j:Fin 0)=>Fin.elim0 j) hf (actual_slack_admitted β)

theorem actual_residual_denominator_positive (β m:ℝ)
    (hg : ∀ U:Config n, 0≤gaugeDensity β U)
    (hp : ∀ U:Config n, gaugeDensity β U ≠ 0 → 0<(vacuum U m).re)
    (U0:Config n) (hflat : 0<gaugeDensity β U0) : 0<(denominator (n:=n) β m).re := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link n, Measure.IsOpenPosMeasure gaugeHaar := fun _=>hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  let F : Config n→ℂ := fun U=>(gaugeDensity β U:ℂ)*vacuum U m
  have hFc : Continuous F := actual_weighted_residual_vacuum_continuous β m
  have hFi : Integrable F (linkMeasure n) := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  let f : Config n→ℝ := fun U=>(F U).re
  have hfc : Continuous f := Complex.continuous_re.comp hFc
  have hfi : Integrable f (linkMeasure n) := Complex.reCLM.integrable_comp hFi
  have hfn : 0≤f := by
    intro U
    change 0<=(↑(gaugeDensity β U)*vacuum U m).re
    rw [Complex.re_ofReal_mul]
    rcases eq_or_ne (gaugeDensity β U) 0 with h0|h0
    · simp [h0]
    · exact mul_nonneg (hg U) (hp U h0).le
  have hf0 : f U0≠0 := by
    change (↑(gaugeDensity β U0)*vacuum U0 m).re≠0
    rw [Complex.re_ofReal_mul]
    exact (mul_pos hflat (hp _ hflat.ne')).ne'
  have hI : 0<∫ U,f U ∂linkMeasure n := integral_pos_of_integrable_nonneg_nonzero hfc hfi hfn hf0
  unfold denominator
  change 0<(∫ U,F U ∂linkMeasure n).re
  change 0<Complex.reCLM (∫ U,F U ∂linkMeasure n)
  rw [←Complex.reCLM.integral_comp_comm hFi]
  exact hI

theorem actual_residual_denominator_real (β m:ℝ)
    (hr : ∀ U:Config n, gaugeDensity β U ≠ 0 → (vacuum U m).im = 0) :
    (denominator (n:=n) β m).im = 0 := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let F : Config n→ℂ := fun U=>(gaugeDensity β U:ℂ)*vacuum U m
  have hFc : Continuous F := actual_weighted_residual_vacuum_continuous β m
  have hFi : Integrable F (linkMeasure n) := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  unfold denominator
  change Complex.imCLM (∫ U,F U ∂linkMeasure n)=0
  rw [←Complex.imCLM.integral_comp_comm hFi]
  have he : (fun U:Config n => Complex.imCLM (F U)) = fun _=>0 := by
    funext U
    change (↑(gaugeDensity β U)*vacuum U m).im=0
    rw [Complex.im_ofReal_mul]
    rcases eq_or_ne (gaugeDensity β U) 0 with h|h
    · simp [h]
    · rw [hr U h,mul_zero]
  rw [he,integral_zero]

#print axioms residual_mass_nonneg
#print axioms residual_mass_pos
#print axioms residual_physical_mass
#print axioms residual_empty
#print axioms residual_empty_read
#print axioms residual_zero_read
#print axioms residual_zero_eqRow
#print axioms residual_vacuum_integrable
#print axioms residual_source_integrable
#print axioms actual_weighted_residual_vacuum_continuous
#print axioms actual_residual_denominator_positive
#print axioms actual_residual_denominator_real
end
end XuGap
