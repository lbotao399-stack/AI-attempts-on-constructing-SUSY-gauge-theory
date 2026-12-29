import XuGap.OriginalNativeLipschitzSquare944
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace XuGap
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 1500000

theorem originalCoshSquareSmall944 (ν t x:ℝ) (hν:0<ν) (ht:t^2≤2*ν):
    Real.cosh (t*x)≤1+(t^2/(2*ν))*(Real.exp (ν*x^2)-1):=by
  let α:=t^2/(2*ν)
  have ha:0≤α:=by positivity
  have hb:α≤1:=(div_le_one (by positivity)).mpr ht
  have hconv:=convexOn_exp.2 (show (0:ℝ)∈univ by simp) (show ν*x^2∈univ by simp)
    (sub_nonneg.mpr hb) ha (by ring : 1-α+α=1)
  have he:(1-α)•(0:ℝ)+α•(ν*x^2)=(t*x)^2/2:=by
    simp only [smul_eq_mul,mul_zero,zero_add]
    unfold α
    field_simp [hν.ne'];ring
  rw [he,smul_eq_mul,smul_eq_mul,Real.exp_zero,mul_one] at hconv
  exact (Real.cosh_le_exp_half_sq _).trans (hconv.trans_eq (by ring))

theorem originalCoshSquareLarge944 (ν t x:ℝ) (hν:0<ν):
    Real.cosh (t*x)≤Real.exp (t^2/(4*ν))*Real.exp (ν*x^2):=by
  have habs:Real.cosh (t*x)≤Real.exp |t*x|:=by
    rw [Real.cosh_eq]
    have h1:=Real.exp_le_exp.mpr (le_abs_self (t*x))
    have h2:=Real.exp_le_exp.mpr (neg_le_abs (t*x))
    linarith
  rw [←Real.exp_add]
  refine habs.trans (Real.exp_le_exp.mpr ?_)
  rw [abs_mul]
  apply (le_of_mul_le_mul_left (a:=4*ν) _ (by positivity))
  have ht:|t|^2=t^2:=sq_abs _
  have hx:|x|^2=x^2:=sq_abs _
  have h:=sq_nonneg (2*ν*|x|-|t|)
  field_simp [hν.ne']
  rw [←ht,←hx]
  nlinarith only [h]

variable {X:Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [IsProbabilityMeasure μ]

/-- Any actual bounded compact random variable with square exponential
moment M has uniform cosh mgf. Constants independent of total sample
volume; no Gaussian approximation. -/
theorem originalSquareCoshMgf944 (ν t M:ℝ) (hν:0<ν) (hM:1≤M)
    (g:X→ℝ) (hg:Continuous g)
    (hsq:(∫ x,Real.exp (ν*(g x)^2) ∂μ)≤M):
    (∫ x,Real.cosh (t*g x) ∂μ)≤Real.exp (M*t^2/(2*ν)):=by
  have h1:Integrable (fun x=>Real.cosh (t*g x)) μ:=
    (Real.continuous_cosh.comp (continuous_const.mul hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2:Integrable (fun x=>Real.exp (ν*(g x)^2)) μ:=
    (Real.continuous_exp.comp (continuous_const.mul (hg.pow _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let α:=t^2/(2*ν)
  have ha:0≤α:=by positivity
  by_cases hs:t^2≤2*ν
  · have he:Integrable (fun x=>1+α*(Real.exp (ν*(g x)^2)-1)) μ:=
      (integrable_const _).add ((h2.sub (integrable_const _)).const_mul _)
    calc
      _≤∫ x,1+α*(Real.exp (ν*(g x)^2)-1) ∂μ:=
        integral_mono h1 he (fun x=>originalCoshSquareSmall944 ν t (g x) hν hs)
      _=1+α*((∫ x,Real.exp (ν*(g x)^2) ∂μ)-1):=by
        rw [integral_add (f:=fun _:X=>(1:ℝ)) (g:=fun x=>α*(Real.exp (ν*(g x)^2)-1))
          (integrable_const _) ((h2.sub (integrable_const _)).const_mul _),integral_const_mul,
          integral_sub h2 (integrable_const _)]
        simp
      _≤1+α*(M-1):=by linarith [mul_le_mul_of_nonneg_left hsq ha]
      _≤Real.exp (α*(M-1)):=by linarith [Real.add_one_le_exp (α*(M-1))]
      _≤_:=Real.exp_le_exp.mpr (by
        have hMα:M*t^2/(2*ν)=α*M:=by unfold α;ring
        rw [hMα]
        exact mul_le_mul_of_nonneg_left (by linarith) ha)
  · have hα:1≤α:=(one_le_div (by positivity)).mpr (le_of_not_ge hs)
    calc
      _≤∫ x,Real.exp (t^2/(4*ν))*Real.exp (ν*(g x)^2) ∂μ:=
        integral_mono h1 (h2.const_mul _) (fun x=>originalCoshSquareLarge944 ν t (g x) hν)
      _=Real.exp (t^2/(4*ν))*(∫ x,Real.exp (ν*(g x)^2) ∂μ):=integral_const_mul _ _
      _≤Real.exp (t^2/(4*ν))*M:=mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
      _≤Real.exp (t^2/(4*ν))*Real.exp (M-1):=mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (M-1)]) (Real.exp_nonneg _)
      _=Real.exp (t^2/(4*ν)+(M-1)):=by rw [Real.exp_add]
      _≤_:=Real.exp_le_exp.mpr (by
        have h:=mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hM)
        have e:t^2/(4*ν)=α/2:=by unfold α;rw [div_div];congr 1;ring
        rw [e]
        have hMα:M*t^2/(2*ν)=M*α:=by unfold α;ring
        rw [hMα]
        nlinarith)

#print axioms originalCoshSquareSmall944
#print axioms originalCoshSquareLarge944
#print axioms originalSquareCoshMgf944
end
end XuGap
