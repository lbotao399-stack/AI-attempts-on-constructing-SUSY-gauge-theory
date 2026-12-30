import ActualResolvent
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Complex.Trigonometric

/-! Only weighted phases are evaluated by continuous functional calculus.
The unweighted phase need not be continuous at spectral zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra ComplexConjugate
open Filter Set Paper.CanonicalOS Step19Prep.Generator
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent F) :=
  cfc_predicate resolventProfile (F.E 1)

theorem resolvent_complex_spectrum (z : ℂ) (hz : z∈spectrum ℂ (resolvent F)) :
    z.re∈Icc 0 1 ∧ z=(z.re:ℂ) := by
  exact ⟨resolvent_spectrum F ((resolvent_selfAdjoint F).spectrumRestricts.apply_mem hz),
    (resolvent_selfAdjoint F).mem_spectrum_eq_re hz⟩

def phase (t : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((t*(z.re⁻¹-1):ℝ) * Complex.I)

@[simp] theorem phase_norm (t : ℝ) (z : ℂ) : ‖phase t z‖=‖z‖ := by
  rw [phase,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

@[simp] theorem phase_zero (t : ℝ) : phase t 0=0 := by simp [phase]
@[simp] theorem phase_zero_time (z : ℂ) : phase 0 z=z := by simp [phase]

theorem phase_continuous_zero (t : ℝ) : ContinuousAt (phase t) 0 := by
  rw [ContinuousAt,phase_zero,tendsto_zero_iff_norm_tendsto_zero]
  simp only [phase_norm]
  simpa using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto

theorem phase_continuousOn (t : ℝ) :
    ContinuousOn (phase t) (spectrum ℂ (resolvent F)) := by
  intro z hz
  by_cases he : z=0
  · subst z
    exact (phase_continuous_zero t).continuousWithinAt
  · have hp : z.re≠0 := by
      intro h
      apply he
      rw [(resolvent_complex_spectrum F z hz).2,h,Complex.ofReal_zero]
    have h1 : ContinuousAt (fun z:ℂ=>z.re⁻¹-1) z :=
      (Complex.continuous_re.continuousAt.inv₀ hp).sub continuousAt_const
    have h2 : ContinuousAt (fun z:ℂ=>((t*(z.re⁻¹-1):ℝ):ℂ)*Complex.I) z :=
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul h1)).mul continuousAt_const
    exact (continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp h2)).continuousWithinAt

theorem phase_mul (s t : ℝ) (z : ℂ) :
    phase s z * phase t z=z*phase (s+t) z := by
  unfold phase
  rw [show (s+t)*(z.re⁻¹-1)=s*(z.re⁻¹-1)+t*(z.re⁻¹-1) by ring]
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem phase_star_mul (t : ℝ) (z : ℂ) (hz : z=(z.re:ℂ)) :
    star (phase t z)*phase t z=z*z := by
  have h : star z=z := by rw [hz]; simp
  have hnorm : star (phase t z)*phase t z=(‖phase t z‖:ℂ)^2 := by
    exact Complex.conj_mul' _
  rw [hnorm,phase_norm]
  have hnorm' : star z*z=(‖z‖:ℂ)^2 := by
    exact Complex.conj_mul' _
  rw [←hnorm',h]

def phaseOp (t : ℝ) : S.H→L[ℂ] S.H := cfc (phase t) (resolvent F)

theorem phaseOp_zero : phaseOp F 0=resolvent F := by
  rw [phaseOp,cfc_congr (fun z _=>phase_zero_time z),cfc_id' ℂ _ (resolvent_selfAdjoint F).isStarNormal]

theorem phaseOp_mul (s t : ℝ) :
    phaseOp F s*phaseOp F t=resolvent F*phaseOp F (s+t) := by
  unfold phaseOp
  calc
    _ = cfc (fun z=>phase s z*phase t z) (resolvent F) :=
      (cfc_mul _ _ _ (phase_continuousOn F s) (phase_continuousOn F t)).symm
    _ = cfc (fun z=>z*phase (s+t) z) (resolvent F) := cfc_congr fun z _=>phase_mul s t z
    _ = _ := by rw [cfc_mul (fun z : ℂ=>z) (phase (s+t)) (resolvent F) continuousOn_id (phase_continuousOn F (s+t)),
      cfc_id' ℂ _ (resolvent_selfAdjoint F).isStarNormal]

theorem phaseOp_comm (t : ℝ) :
    Commute (phaseOp F t) (resolvent F) := by
  unfold phaseOp
  exact (resolvent_selfAdjoint F).commute_cfc (Commute.refl _) _

theorem phaseOp_star_mul (t : ℝ) :
    star (phaseOp F t)*phaseOp F t=resolvent F*resolvent F := by
  unfold phaseOp
  rw [←cfc_star,←cfc_mul _ _ _ (phase_continuousOn F t).star (phase_continuousOn F t)]
  have he : cfc (fun z:ℂ=>star (phase t z)*phase t z) (resolvent F)=
      cfc (fun z:ℂ=>z*z) (resolvent F) :=
    cfc_congr fun z hz=>phase_star_mul t z (resolvent_complex_spectrum F z hz).2
  rw [he,cfc_mul (fun z : ℂ=>z) (fun z : ℂ=>z) _ continuousOn_id continuousOn_id,
    cfc_id' ℂ _ (resolvent_selfAdjoint F).isStarNormal]

theorem phaseOp_norm (t : ℝ) (x : S.H) : ‖phaseOp F t x‖=‖resolvent F x‖ := by
  have hR : (resolvent F).adjoint=resolvent F := (resolvent_selfAdjoint F).star_eq
  have h := phaseOp_star_mul F t
  change (phaseOp F t).adjoint.comp (phaseOp F t)=(resolvent F).comp (resolvent F) at h
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right,h,hR]

end Step19Prep.Spectral
