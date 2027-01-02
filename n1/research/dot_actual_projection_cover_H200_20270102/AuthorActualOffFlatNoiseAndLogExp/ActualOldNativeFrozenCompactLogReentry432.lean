import ActualOldNativeAllChannelFrozenProfile432
import ActualOldCompactGivenMinSameRaw432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
/-! Literal frozen skew/arcsine logarithm equals the actual compact
group logarithm on the positive hemisphere chord<1. This permits
use of the exact smooth original local inverse for the fixed
support of the shrinking frozen profile (not just at identity). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

theorem actualOldNativeFrozenQuaternionVector432(u:SU2):
    actualOldNativeFrozenSkewVector432 u=
      ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im]:=by
  funext c
  unfold actualOldNativeFrozenSkewVector432
  rw [fundamental_form u]
  fin_cases c <;>
    simp [colorCoeff,traceReal,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] <;> ring

theorem actualOldNativeFrozenCompactLogReentry432(u:SU2)(hsmall:chord u<1):
    actualOldNativeFrozenSmallLog432 u=actualOldCompactLogVector432 u:=by
  let θ:=angle u
  have hθ0:0≤θ:=Real.arccos_nonneg _
  have hre:0<(fundamental u 0 0).re:=by
    have hc:=chord_sq u
    have hn:0≤chord u:=Real.sqrt_nonneg _
    have hsq:chord u^2<1:=by
      have hh:0<(1-chord u)*(1+chord u):=mul_pos (by linarith) (by linarith)
      nlinarith
    linarith
  have hθπ:θ<Real.pi/2:=Real.arccos_lt_pi_div_two.mpr hre
  have hsn:0≤Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hphys:=physicalUnitNorm u
  rw [←nativeAngleCos u] at hphys
  have hsin:Real.sin θ^2=(fundamental u 0 0).im^2+
      (fundamental u 0 1).re^2+(fundamental u 0 1).im^2:=by
    dsimp [θ]
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  have hr:actualOldNativeFrozenSkewRadius432 u=Real.sin θ:=by
    unfold actualOldNativeFrozenSkewRadius432
    rw [actualOldNativeFrozenQuaternionVector432]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    have hh:(fundamental u 0 1).im^2+(fundamental u 0 1).re^2+
      (fundamental u 0 0).im^2=Real.sin θ^2:=by linarith
    rw [hh,Real.sqrt_sq hsn]
  have ha:Real.arcsin (Real.sin θ)=θ:=Real.arcsin_sin
    (by linarith [Real.pi_pos]) hθπ.le
  funext c
  unfold actualOldNativeFrozenSmallLog432 actualOldCompactLogVector432
  rw [hr,actualOldNativeFrozenQuaternionVector432,ha]
  change (if Real.sin θ=0 then 1 else θ/Real.sin θ)*_=(θ/Real.sin θ)*_
  by_cases hz:Real.sin θ=0
  · have hq:∑c:Fin 3,(actualOldNativeFrozenSkewVector432 u c)^2=0:=by
      have hh:actualOldNativeFrozenSkewRadius432 u=0:=hr.trans hz
      unfold actualOldNativeFrozenSkewRadius432 at hh
      have hp:0≤∑c:Fin 3,(actualOldNativeFrozenSkewVector432 u c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
      have he:=Real.sq_sqrt hp
      rw [hh] at he
      linarith
    have hc:(actualOldNativeFrozenSkewVector432 u c)^2≤0:=
      (Finset.single_le_sum (fun j _=>sq_nonneg (actualOldNativeFrozenSkewVector432 u j)) (Finset.mem_univ c)).trans_eq hq
    have hv:actualOldNativeFrozenSkewVector432 u c=0:=by nlinarith
    rw [actualOldNativeFrozenQuaternionVector432] at hv
    simp [hz,hv]
  · simp [hz]

theorem actualOldNativeFrozenSmallLogSq432(u:SU2)(hsmall:chord u<1):
    ∑c:Fin 3,(actualOldNativeFrozenSmallLog432 u c)^2=(angle u)^2:=by
  rw [actualOldNativeFrozenCompactLogReentry432 u hsmall]
  exact actualOldCompactLogVectorSq432 u (hsmall.trans (by norm_num))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenQuaternionVector432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenCompactLogReentry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrozenSmallLogSq432
