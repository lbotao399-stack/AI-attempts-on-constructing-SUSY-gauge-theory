import ActualOldCompactAngleScalarDerivative432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! True positive but nonantipodal physical compact angle:
directional derivative of squared principal angle is twice
the original Lie log dot the same left physical strike. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFrameExpGroupZero432:actualFrameExpGroup 0=(1:SU2):=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup 0)=(1:Mat2)
  rw [actualFrameExpGroupMatrix,actualFrameExpAtZero432]

theorem actualOldCompactPositiveAngleDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hθ:0<angle u)(hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  let f:=fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re
  have hf:HasDerivAt f (-∑c:Fin 3,X c*actualOldCompactVector432 u c) 0:=
    actualOldCompactScalarLeftExpDerivative432 u X
  have hf0:f 0=(fundamental u 0 0).re:=by simp [f,actualOldFrameExpGroupZero432]
  have hθπ:angle u<Real.pi:=angleLtPi u hu
  have h1:f 0≠-1:=by
    intro hh
    have h:=hθπ
    unfold angle at h
    rw [←hf0,hh,Real.arccos_neg_one] at h
    exact (lt_irrefl _ h)
  have h2:f 0≠1:=by
    intro hh
    have h:=hθ
    unfold angle at h
    rw [←hf0,hh,Real.arccos_one] at h
    exact (lt_irrefl _ h)
  have hs0:0<Real.sin (angle u):=Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hs:Real.sqrt (1-(f 0)^2)=Real.sin (angle u):=by
    rw [hf0,←nativeAngleCos u]
    have he:1-(Real.cos (angle u))^2=(Real.sin (angle u))^2:=by nlinarith [Real.sin_sq_add_cos_sq (angle u)]
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hs0]
  have hh:=((Real.hasDerivAt_arccos h1 h2).comp 0 hf).pow 2
  have he:
      (fun t:ℝ=>(Real.arccos (f t))^2)=
        (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2):=rfl
  change HasDerivAt (fun t:ℝ=>(Real.arccos (f t))^2) _ 0 at hh
  rw [he] at hh
  have hval:Real.arccos (f 0)=angle u:=by rw [hf0];rfl
  change HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
    (2*(Real.arccos (f 0))^(2-1)*(-(1/Real.sqrt (1-(f 0)^2))*(-∑c:Fin 3,X c*actualOldCompactVector432 u c))) 0 at hh
  rw [hval,hs] at hh
  have hd:2*(angle u)^(2-1)*(-(1/Real.sin (angle u))*(-∑c:Fin 3,X c*actualOldCompactVector432 u c))=
      2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c:=by
    norm_num [actualOldCompactLogVector432,actualOldCompactVector432]
    simp only [←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  simpa only [←mul_assoc,hd] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactPositiveAngleDerivative432
