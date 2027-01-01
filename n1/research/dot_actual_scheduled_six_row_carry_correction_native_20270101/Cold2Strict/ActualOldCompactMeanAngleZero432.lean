import ActualOldCompactMeanAngleMin432
import ActualOldCompactZeroAngleDerivative432
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Literal actual common-left angle minimizer has exact
mean-zero actual Lie logarithms. Identity angle derivative is
included, no division by vanishing sin in this step. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMeanAngleZero432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (hsmall:∀i,chord (c*h i)<2)(k:Fin 3):
    ∑i:I,actualOldCompactLogVector432 (c*h i) k=0:=by
  let X:Fin 3→ℝ:=Pi.single k 1
  let f:ℝ→ℝ:=fun t=>actualOldCompactMeanAngleCost432 h (actualFrameExpGroup (t • X)*c)
  have hloc:IsLocalMin f 0:=Filter.Eventually.of_forall (fun t=>by
    have hf0:f 0=actualOldCompactMeanAngleCost432 h c:=by simp [f,actualOldFrameExpGroupZero432]
    rw [hf0]
    exact hmin _)
  have hline:HasDerivAt f (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a) 0:=by
    have hsum:HasDerivAt (fun t:ℝ=>∑i:I,angle (actualFrameExpGroup (t • X)*(c*h i))^2)
        (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a) 0:=by
      apply HasDerivAt.fun_sum
      intro i _
      exact actualOldCompactAngleSquareDerivative432 (c*h i) X (hsmall i)
    have he:(fun t:ℝ=>∑i:I,angle (actualFrameExpGroup (t • X)*(c*h i))^2)=f:=by
      funext t
      unfold f actualOldCompactMeanAngleCost432
      simp [mul_assoc]
    rwa [he] at hsum
  have hzero: (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a)=0:=
    hline.deriv.symm.trans hloc.deriv_eq_zero
  have he:∀i:I,∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a=
       actualOldCompactLogVector432 (c*h i) k:=by
    intro i
    rw [Finset.sum_eq_single k]
    · simp [X]
    · intro a _ ha
      simp [X,Pi.single_eq_of_ne ha]
    · simp
  simp_rw [he,←Finset.mul_sum] at hzero
  linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMeanAngleZero432
