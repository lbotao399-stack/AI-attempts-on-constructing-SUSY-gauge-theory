import ActualOldCompactPositiveAngleDerivative432
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Basic

/-! True identity endpoint is not a singular angle squared
derivative: principal angle squared of actual Exp(tX) equals
t² times physical direction squared near zero. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldCompactAngleExp432(v:Fin 3→ℝ)
    (h:Real.sqrt (∑c,v c^2)≤Real.pi):
    angle (actualFrameExpGroup v)=Real.sqrt (∑c,v c^2):=by
  let s:=∑c,v c^2
  have hs:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  unfold angle
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  change Real.arccos ((quat (actualFrameCosSeries s) _ _ _) 0 0).re=Real.sqrt s
  have he:((quat (actualFrameCosSeries s) (actualFrameSincSeries s*v 2)
      (actualFrameSincSeries s*v 1) (actualFrameSincSeries s*v 0)) 0 0).re=actualFrameCosSeries s:=by
    simp [quat,Complex.add_re,Complex.mul_re]
  rw [he,←Real.sq_sqrt hs,actualFrameCosSquareEval,Real.arccos_cos (Real.sqrt_nonneg _) h]
  rw [Real.sq_sqrt hs]

theorem actualOldCompactZeroAngleDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hθ:angle u=0)(hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  have hz:actualOldCompactLogVector432 u=0:=by funext c; simp [actualOldCompactLogVector432,hθ]
  have he:=actualOldCompactLogExp432 u hu
  rw [hz,actualOldFrameExpGroupZero432] at he
  rw [←he]
  simp only [mul_one]
  have hval:2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c=0:=by simp [hz]
  have hz1:actualOldCompactLogVector432 (1:SU2)=0:=by rw [he];exact hz
  rw [hz1]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  let s:=∑c:Fin 3,X c^2
  let r:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hr:0≤r:=Real.sqrt_nonneg _
  have hslope:∀t:ℝ,∑c:Fin 3,(t • X) c^2=t^2*s:=by
    intro t
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,s,Finset.mul_sum]
  have hroot:∀t:ℝ,Real.sqrt (∑c:Fin 3,(t • X) c^2)=|t| * r:=by
    intro t
    rw [hslope,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]
  have hc:ContinuousAt (fun t:ℝ=>|t| * r) 0:=(continuous_abs.mul continuous_const).continuousAt
  have ht:∀ᶠ t:ℝ in nhds 0, |t| * r<Real.pi:=by
    apply hc.eventually_lt continuousAt_const
    simp [Real.pi_pos]
  have hfun:(fun t:ℝ=>angle (actualFrameExpGroup (t • X))^2)=ᶠ[nhds 0]
      (fun t:ℝ=>t^2*s):=by
    filter_upwards [ht] with t ht
    have hh:=actualOldCompactAngleExp432 (t • X) (by rw [hroot]; exact ht.le)
    rw [hh,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),hslope]
  have hd:HasDerivAt (fun t:ℝ=>t^2*s) 0 0:=by
    simpa using ((hasDerivAt_id 0).pow 2).mul_const s
  exact hd.congr_of_eventuallyEq hfun

theorem actualOldCompactAngleSquareDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  by_cases h:angle u=0
  · exact actualOldCompactZeroAngleDerivative432 u X h hu
  · exact actualOldCompactPositiveAngleDerivative432 u X
      (lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm h)) hu
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactAngleSquareDerivative432
