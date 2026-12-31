import ActualNativeHaarEvenMomentRecurrence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact radial moment identity on the same ACTUAL original
Haar group. The radial integrals are precisely the interval
integrals already used by OriginalCompactNoise944. -/
noncomputable section
namespace XuGap.ActualNativeHaarRadialMomentEquality
open MeasureTheory Filter
open scoped BigOperators Interval
open XuGap.ActualNativeSU2HaarRotorCoordinates
open XuGap.ActualNativeHaarEvenMomentRecurrence

def radialMoment (k:ℕ):ℝ:=
  (2/Real.pi)*(∫x in (0:ℝ)..Real.pi,(Real.cos x)^k*(Real.sin x)^2)

theorem radialMoment_zero:radialMoment 0=1:=by
  unfold radialMoment
  simp only [pow_zero,one_mul,integral_sin_sq,Real.sin_zero,Real.cos_zero,
    Real.sin_pi,Real.cos_pi,zero_mul,sub_zero,add_zero]
  field_simp [Real.pi_ne_zero]

theorem radialMoment_odd (k:ℕ)(hk:Odd k):radialMoment k=0:=by
  let f:=fun x:ℝ=>(Real.cos x)^k*(Real.sin x)^2
  have he:(∫x in (0:ℝ)..Real.pi,f (Real.pi-x))=
      ∫x in (0:ℝ)..Real.pi,f x:=by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  have hfun:(fun x=>f (Real.pi-x))=(fun x=>-f x):=by
    funext x
    simp [f,Real.cos_pi_sub,Real.sin_pi_sub,hk.neg_pow]
  rw [hfun,intervalIntegral.integral_neg] at he
  have hz:(∫x in (0:ℝ)..Real.pi,f x)=0:=by linarith
  simp [radialMoment,f, hz]

def radialPrimitive (j:ℕ)(x:ℝ):ℝ:=
  (Real.cos x)^(2*j+1)*(Real.sin x)^3

def radialDerivative (j:ℕ)(x:ℝ):ℝ:=
  -(2*(j:ℝ)+1)*((Real.cos x)^(2*j)*(Real.sin x)^2)+
    (2*(j:ℝ)+4)*((Real.cos x)^(2*(j+1))*(Real.sin x)^2)

theorem radialPrimitive_deriv (j:ℕ)(x:ℝ):
    HasDerivAt (radialPrimitive j) (radialDerivative j x) x:=by
  have h:=(((Real.hasDerivAt_cos x).pow (2*j+1)).mul
    ((Real.hasDerivAt_sin x).pow 3))
  convert h using 1
  unfold radialDerivative
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,show 3-1=2 by decide]
  rw [show 2*(j+1)=2*j+2 by omega,pow_add,
    pow_succ (Real.cos x) (2*j)]
  have hs:Real.sin x^2=1-Real.cos x^2:=by
    linarith [Real.sin_sq_add_cos_sq x]
  -- The first term reduces sin^4 to sin²(1−cos²).
  ring_nf
  rw [show Real.sin x^4=(Real.sin x)^2*(1-Real.cos x^2) by
    rw [←hs];ring]
  ring

theorem radial_even_recurrence (j:ℕ):
    (2*(j:ℝ)+4)*radialMoment (2*(j+1))=
      (2*(j:ℝ)+1)*radialMoment (2*j):=by
  have hi:IntervalIntegrable (radialDerivative j) volume 0 Real.pi:=by
    apply Continuous.intervalIntegrable
    unfold radialDerivative
    fun_prop
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ =>radialPrimitive_deriv j x) hi
  have hz:radialPrimitive j Real.pi-radialPrimitive j 0=0:=by
    simp [radialPrimitive]
  rw [hz] at he
  unfold radialDerivative at he
  have h1:IntervalIntegrable (fun x:ℝ=>(Real.cos x)^(2*j)*(Real.sin x)^2)
      volume 0 Real.pi:=by apply Continuous.intervalIntegrable;fun_prop
  have h2:IntervalIntegrable (fun x:ℝ=>(Real.cos x)^(2*(j+1))*(Real.sin x)^2)
      volume 0 Real.pi:=by apply Continuous.intervalIntegrable;fun_prop
  rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  unfold radialMoment
  linear_combination (2/Real.pi)*he

theorem actual_even_radial_moment (j:ℕ):haarMoment (2*j)=radialMoment (2*j):=by
  induction j with
  | zero=>simp [haarMoment_zero,radialMoment_zero]
  | succ j ih=>
    have h:=actual_haar_even_recurrence j
    have r:=radial_even_recurrence j
    rw [ih] at h
    have hp:0<2*(j:ℝ)+4:=by positivity
    exact mul_left_cancel₀ hp.ne' (h.trans r.symm)

theorem actual_all_radial_moment (k:ℕ):haarMoment k=radialMoment k:=by
  rcases Nat.even_or_odd k with h|h
  · obtain ⟨j,rfl⟩:=h
    simpa [two_mul] using actual_even_radial_moment j
  · rw [haarMoment_odd k h,radialMoment_odd k h]

end XuGap.ActualNativeHaarRadialMomentEquality
#print axioms XuGap.ActualNativeHaarRadialMomentEquality.actual_all_radial_moment
