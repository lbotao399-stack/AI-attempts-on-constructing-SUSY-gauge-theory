import RealTimeGroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! All-real-time oriented interval FTC for the bounded weighted phase,
followed by the actual resolvent-injective transfer onto dom H. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra Interval
open Filter Set MeasureTheory Paper.CanonicalOS Step19Prep.Generator
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

/-- The weighted phase admits a scalar differential identity even though
the unweighted phase is not continuous at z=0. At spectral zero this
identity is exactly 0=0, not an assumption of positive minimum energy. -/
theorem weighted_phase_deriv (z : ℂ) (hz : z=(z.re:ℂ)) (t : ℝ) :
    HasDerivAt (fun s:ℝ=>z*phase s z) (Complex.I*(1-z)*phase t z) t := by
  by_cases h : z=0
  · subst z
    simpa only [zero_mul,phase_zero,mul_zero] using hasDerivAt_const t (0:ℂ)
  · have hn : z.re≠0 := by
      intro hh
      apply h
      rw [hz,hh,Complex.ofReal_zero]
    have hA : HasDerivAt (fun s:ℝ=>(s:ℂ)*((z.re⁻¹-1:ℝ):ℂ)*Complex.I)
        (((z.re⁻¹-1:ℝ):ℂ)*Complex.I) t := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const ((z.re⁻¹-1:ℝ):ℂ)).mul_const Complex.I
    have hD := (hA.cexp.const_mul z).const_mul z
    have hphase : (fun s:ℝ=>z*phase s z) =
      fun s:ℝ=>z*(z*Complex.exp ((s:ℂ)*((z.re⁻¹-1:ℝ):ℂ)*Complex.I)) := by
      funext s
      rw [phase,Complex.ofReal_mul]
    have he : z*((z.re⁻¹-1:ℝ):ℂ)=1-z := by
      calc
        _ = ((z.re*(z.re⁻¹-1):ℝ):ℂ) := by nth_rw 1 [hz]; rw [Complex.ofReal_mul]
        _ = ((1-z.re:ℝ):ℂ) := by rw [mul_sub,mul_inv_cancel₀ hn,mul_one]
        _ = _ := by rw [Complex.ofReal_sub,Complex.ofReal_one,←hz]
    have hd : z*(z*(Complex.exp ((t:ℂ)*((z.re⁻¹-1:ℝ):ℂ)*Complex.I)*
        (((z.re⁻¹-1:ℝ):ℂ)*Complex.I)))=Complex.I*(1-z)*phase t z := by
      rw [phase,Complex.ofReal_mul]
      calc
        _ = z*Complex.exp ((t:ℂ)*((z.re⁻¹-1:ℝ):ℂ)*Complex.I)*Complex.I*
            (z*((z.re⁻¹-1:ℝ):ℂ)) := by ring
        _ = _ := by rw [he]; ring
    rw [hphase]
    rw [hd] at hD
    exact hD

theorem scalar_phase_ftc (z : ℂ) (hz : z=(z.re:ℂ)) (t : ℝ) :
    z*(phase t z-z)=Complex.I*(1-z)*(∫ s in (0:ℝ)..t,phase s z) := by
  have hi : Continuous (fun s=>Complex.I*(1-z)*phase s z) := by unfold phase; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>weighted_phase_deriv z hz s)
    (hi.intervalIntegrable (μ:=volume) 0 t)
  rw [intervalIntegral.integral_const_mul,phase_zero_time] at h
  rw [h,mul_sub]

def idProfile : C(spectrum ℂ (resolvent F),ℂ) :=
  (ContinuousMap.id ℂ).restrict (spectrum ℂ (resolvent F))

theorem phase_profile_integral (t : ℝ) :
    idProfile F*(phaseProfile F t-idProfile F)=
      Complex.I • ((1-idProfile F)*(∫ s in (0:ℝ)..t,phaseProfile F s)) := by
  ext z
  change (z:ℂ)*(phase t z-z)=Complex.I*((1-(z:ℂ))*
    ((∫ s in (0:ℝ)..t,phaseProfile F s) z))
  have hh := (ContinuousMap.evalCLM ℂ z).intervalIntegral_comp_comm
    ((phaseProfile_continuous F).intervalIntegrable (μ:=volume) 0 t)
  change (∫ s in (0:ℝ)..t,phase s z)=((∫ s in (0:ℝ)..t,phaseProfile F s) z) at hh
  rw [←hh,←mul_assoc]
  exact scalar_phase_ftc z (resolvent_complex_spectrum F z z.property).2 t

theorem phaseOp_integral (t : ℝ) :
    resolvent F*(phaseOp F t-resolvent F)=
      Complex.I • ((1-resolvent F)*(∫ s in (0:ℝ)..t,phaseOp F s)) := by
  let φ := cfcHom (R:=ℂ) (resolvent_selfAdjoint F).isStarNormal
  have hid : φ (idProfile F)=resolvent F := cfcHom_id _
  have hphase (s : ℝ) : φ (phaseProfile F s)=phaseOp F s :=
    (cfc_apply _ _ (resolvent_selfAdjoint F).isStarNormal (phase_continuousOn F s)).symm
  have hint := (cfcL (R:=ℂ) (resolvent_selfAdjoint F).isStarNormal).intervalIntegral_comp_comm
    ((phaseProfile_continuous F).intervalIntegrable (μ:=volume) 0 t)
  change (∫ s in (0:ℝ)..t,φ (phaseProfile F s))=φ (∫ s in (0:ℝ)..t,phaseProfile F s) at hint
  simp_rw [hphase] at hint
  have h := congrArg φ (phase_profile_integral F t)
  simp only [map_mul,map_sub,map_smul,map_one,hid,hphase,←hint] at h
  exact h

/-- Cancellation of the injected resolvent on the same Hilbert removes
the extra R factor from the continuous-calculus identity. -/
theorem realTime_range_integral (y : S.H) (t : ℝ) :
    realTime F t (resolvent F y)-resolvent F y=
      Complex.I • ∫ s in (0:ℝ)..t,realTime F s (y-resolvent F y) := by
  apply resolvent_injective F
  rw [map_sub,realTime_on_range,map_smul]
  have h := congrArg (fun A : S.H→L[ℂ] S.H=>A y) (phaseOp_integral F t)
  have hcomm (s : ℝ) : resolvent F (realTime F s (y-resolvent F y))=
    phaseOp F s y-resolvent F (phaseOp F s y) := by
    have hc := congrArg (fun A : S.H→L[ℂ] S.H=>A (y-resolvent F y))
      (realTime_resolvent_comm F s).eq
    change realTime F s (resolvent F (y-resolvent F y))=
      resolvent F (realTime F s (y-resolvent F y)) at hc
    rw [←hc,realTime_on_range,map_sub]
    have hcs := congrArg (fun A:S.H→L[ℂ] S.H=>A y) (phaseOp_comm F s).eq
    change phaseOp F s (resolvent F y)=resolvent F (phaseOp F s y) at hcs
    rw [hcs]
  have he := (resolvent F).intervalIntegral_comp_comm ((realTime_strong F (y-resolvent F y)).intervalIntegrable (μ:=volume) 0 t)
  rw [←he]
  simp_rw [hcomm]
  have hEvaluation := (ContinuousLinearMap.apply ℂ S.H y).intervalIntegral_comp_comm
    ((phaseOp_continuous F).intervalIntegrable (μ:=volume) 0 t)
  have hE := (resolvent F).intervalIntegral_comp_comm
    (((ContinuousLinearMap.apply ℂ S.H y).continuous.comp (phaseOp_continuous F)).intervalIntegrable (μ:=volume) 0 t)
  change (∫ s in (0:ℝ)..t,phaseOp F s y)=((∫ s in (0:ℝ)..t,phaseOp F s) y) at hEvaluation
  change (∫ s in (0:ℝ)..t,resolvent F (phaseOp F s y))=
    resolvent F (∫ s in (0:ℝ)..t,phaseOp F s y) at hE
  have hC : Continuous (fun s=>phaseOp F s y) :=
    (ContinuousLinearMap.apply ℂ S.H y).continuous.comp (phaseOp_continuous F)
  have hCr : Continuous (fun s=>resolvent F (phaseOp F s y)) := (resolvent F).continuous.comp hC
  rw [intervalIntegral.integral_sub (hC.intervalIntegrable (μ:=volume) 0 t)
    (hCr.intervalIntegrable (μ:=volume) 0 t),hE,hEvaluation]
  simpa only [mul_apply_eq_comp,sub_apply,map_sub,smul_apply,
    one_apply_eq_self] using h

theorem realTime_range_derivative (y : S.H) :
    HasDerivAt (fun t=>realTime F t (resolvent F y))
      (Complex.I • (y-resolvent F y)) 0 := by
  have hC := realTime_strong F (y-resolvent F y)
  have hD := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable (μ:=volume) 0 0)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have h := hD.const_smul Complex.I
  have he : (fun t=>realTime F t (resolvent F y))=
    fun t=>resolvent F y+Complex.I • ∫ s in (0:ℝ)..t,realTime F s (y-resolvent F y) := by
    funext t
    rw [←realTime_range_integral F y t,add_sub_cancel]
  rw [he]
  simpa only [realTime_zero,one_apply_eq_self,Pi.smul_apply] using h.const_add (resolvent F y)

end Step19Prep.Spectral
