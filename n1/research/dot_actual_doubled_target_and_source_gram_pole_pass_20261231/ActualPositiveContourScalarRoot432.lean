import ActualAnalyticLaurentLiftContour432
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar spectral identity of the literal actual positive contour
root. The parameter t∈[0,1] already includes the normalized
(2πi)^-1 d z factor, so there is no further normalization. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Interval

def actualPositiveContourScalar432 (m M λ:ℝ):ℂ:=
  ∫ t in (0:ℝ)..1,
    let phase:=Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))
    let z:=(((m+M)/2:ℝ):ℂ)+((M/2:ℝ):ℂ)*phase
    Complex.exp (Complex.log z/2)*(z-(λ:ℂ))⁻¹*((M/2:ℝ):ℂ)*phase

theorem actualPositiveContourScalarOfReal432 (m M λ:ℝ)
    (hm:0<m)(h₁:m≤λ)(h₂:λ≤M):
    actualPositiveContourScalar432 m M λ=(Real.sqrt λ:ℂ):=by
  let c:ℂ:=(((m+M)/2:ℝ):ℂ)
  let r:ℝ:=M/2
  let f:ℂ→ℂ:=fun z=>Complex.exp (Complex.log z/2)
  let F:ℝ→ℂ:=fun θ=>(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)*
    (circleMap c r θ-(λ:ℂ))⁻¹*f (circleMap c r θ)
  have hr:0<r:=by dsimp [r]; linarith
  have hλ:0<λ:=hm.trans_le h₁
  have hball:(λ:ℂ)∈Metric.ball c r:=by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(λ:ℂ)-(((m+M)/2:ℝ):ℂ)‖<M/2
    rw [←Complex.ofReal_sub,Complex.norm_real]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hRe:∀z∈Metric.closedBall c r,0<z.re:=by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hre:|(z-c).re|≤r:=(Complex.abs_re_le_norm _).trans hz
    have hl:= (abs_le.mp hre).1
    simp only [Complex.sub_re,c,Complex.ofReal_re,r] at hl
    linarith
  have hDiff:DifferentiableOn ℂ f (Metric.closedBall c r):=by
    intro z hz
    have hsl:z∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (hRe z hz))
    exact (Complex.analyticAt_exp.comp ((analyticAt_id.clog hsl).div_const (2:ℂ))).differentiableAt.differentiableWithinAt
  have hDC:DiffContOnCl ℂ f (Metric.ball c r):=by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    exact hDiff
  have hC:=hDC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hball
  have hCircle:circleIntegral (fun z:ℂ=>(z-(λ:ℂ))⁻¹ • f z) c r=
      Complex.I*(∫ θ in (0:ℝ)..2*Real.pi,F θ):=by
    unfold circleIntegral
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    rw [deriv_circleMap,circleMap_zero]
    simp only [smul_eq_mul,F]
    ring
  rw [hCircle] at hC
  simp only [smul_eq_mul] at hC
  have hp:(2*Real.pi:ℝ)≠0:=by positivity
  have hpC:((2*Real.pi:ℝ):ℂ)≠0:=by exact_mod_cast hp
  have hsubst:=intervalIntegral.integral_comp_mul_right (a:=0)(b:=1) F hp
  simp only [zero_mul,one_mul] at hsubst
  have hEq:actualPositiveContourScalar432 m M λ=
      ∫ t in (0:ℝ)..1,F (t*(2*Real.pi)):=by
    unfold actualPositiveContourScalar432
    apply intervalIntegral.integral_congr
    intro t _
    unfold F f circleMap c r
    push_cast
    have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ))=(t:ℂ)*(2*Real.pi:ℂ)*Complex.I:=by ring
    rw [he]
    ring
  rw [hEq,hsubst]
  have hn:(2*↑Real.pi*Complex.I:ℂ)≠0:=mul_ne_zero (by exact_mod_cast hp) Complex.I_ne_zero
  have hScale:((2*Real.pi:ℝ)⁻¹:ℝ) • (∫ θ in (0:ℝ)..2*Real.pi,F θ)=f (λ:ℂ):=by
    rw [Complex.real_smul]
    push_cast
    calc
      _=(2*↑Real.pi*Complex.I:ℂ)⁻¹*
         (Complex.I*(∫ θ in (0:ℝ)..2*Real.pi,F θ)):=by
           field_simp [hpC,hn,Complex.I_ne_zero,Real.pi_ne_zero]
           ring
      _=f (λ:ℂ):=hC
  rw [hScale]
  unfold f
  rw [←Complex.ofReal_log hλ.le,←Complex.ofReal_div,←Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hλ]
  congr 1
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPositiveContourScalarOfReal432
