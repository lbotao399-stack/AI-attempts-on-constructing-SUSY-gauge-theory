import ActualOldCompactGivenMinSameRaw432
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Original physical principal-angle cut locus has a strict
negative symmetric directional slope. No differentiability at
the antipode is assumed. Use one actual unit Pauli direction. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

def actualOldCutLocusDirection432:Fin 3→ℝ:=Pi.single 0 1

theorem actualOldCutLocusDirectionSq432:∑c:Fin 3,actualOldCutLocusDirection432 c^2=1:=by
  simp [actualOldCutLocusDirection432,Fin.sum_univ_three,Pi.single_apply]

theorem actualOldCompactAntipodalMatrix432(u:SU2)(hu:angle u=Real.pi):
    fundamental u=-(1:Mat2):=by
  have hcos:(fundamental u 0 0).re=-1:=by rw [←nativeAngleCos u,hu,Real.cos_pi]
  have hnorm:=physicalUnitNorm u
  have h1:(fundamental u 0 0).im=0:=by
    nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
  have h2:(fundamental u 0 1).re=0:=by
    nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).im]
  have h3:(fundamental u 0 1).im=0:=by
    nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re]
  rw [actualOldCompactQuaternionForm432 u,hcos,h1,h2,h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat] 

theorem actualOldCutLocusExpScalar432(t:ℝ):
    (fundamental (actualFrameExpGroup (t • actualOldCutLocusDirection432)) 0 0).re=Real.cos t:=by
  have hs:∑c:Fin 3,(t • actualOldCutLocusDirection432) c^2=t^2:=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,
      actualOldCutLocusDirectionSq432,mul_one]
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,hs,actualFrameCosSquareEval]
  simp [quat,Complex.mul_re,Complex.add_re,←Complex.ofReal_cos]

theorem actualOldCompactAntipodalAngle432(u:SU2)(hu:angle u=Real.pi)(t:ℝ)
    (ht:|t|≤Real.pi):
    angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)=Real.pi-|t|:=by
  unfold angle
  rw [fund_mul,actualOldCompactAntipodalMatrix432 u hu,mul_neg,mul_one,Matrix.neg_apply,Complex.neg_re,
    actualOldCutLocusExpScalar432,Real.arccos_neg]
  rw [←Real.cos_abs t,Real.arccos_cos (abs_nonneg _) ht]

def actualOldCompactSymAngle432(u:SU2)(t:ℝ):ℝ:=
  if angle u=Real.pi then 2*(Real.pi-t)^2 else
    angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2

theorem actualOldCompactSymAngleEq432(u:SU2)(t:ℝ)(ht0:0≤t)(ht1:t≤Real.pi):
    actualOldCompactSymAngle432 u t=
      angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2:=by
  unfold actualOldCompactSymAngle432
  split
  · rename_i hu
    rw [actualOldCompactAntipodalAngle432 u hu t (by simpa [abs_of_nonneg ht0] using ht1),
      actualOldCompactAntipodalAngle432 u hu (-t) (by simpa [abs_of_nonneg ht0] using ht1),abs_neg,abs_of_nonneg ht0]
    ring
  · rfl

theorem actualOldCompactSymAngleDerivative432(u:SU2):
    HasDerivAt (actualOldCompactSymAngle432 u)
      (if angle u=Real.pi then -4*Real.pi else 0) 0:=by
  unfold actualOldCompactSymAngle432
  by_cases hu:angle u=Real.pi
  · simp only [if_pos hu]
    have h1:HasDerivAt (fun t:ℝ=>Real.pi-t) (-1) 0:=(hasDerivAt_id' (0:ℝ)).const_sub Real.pi
    have hh:=(h1.pow 2).const_mul (2:ℝ)
    change HasDerivAt (fun t:ℝ=>2*(Real.pi-t)^2)
      (2*((2:ℝ)*(Real.pi-0)^(2-1)*(-1))) 0 at hh
    rw [show (2*((2:ℝ)*(Real.pi-0)^(2-1)*(-1)))= -4*Real.pi by ring] at hh
    exact hh
  · simp only [if_neg hu]
    have hθ:angle u<Real.pi:=lt_of_le_of_ne (Real.arccos_le_pi _) hu
    have hc:=actualOldCompactChordLtTwoFromAngle432 u hθ
    let a:ℝ:=2*∑c:Fin 3,actualOldCutLocusDirection432 c*actualOldCompactLogVector432 u c
    have h:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2) a 0:=
      actualOldCompactAngleSquareDerivative432 u actualOldCutLocusDirection432 hc
    have hn:HasDerivAt (fun t:ℝ=> -t) (-1) 0:=hasDerivAt_neg' (0:ℝ)
    have hbase:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2) a ((fun t:ℝ=> -t) 0):=by simpa using h
    have hneg:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2) (-a) 0:=by
      simpa [Function.comp_def] using hbase.comp 0 hn
    have hh:=h.add hneg
    change HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2) (a+(-a)) 0 at hh
    simpa only [add_neg_cancel] using hh

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactSymAngleDerivative432
