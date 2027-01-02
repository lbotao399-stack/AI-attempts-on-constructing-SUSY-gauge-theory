import ActualOldFrameExpGroupCore432
import OriginalActualNativeAdditiveAxialCurl851
import ActualOldNativeOriginalGeneratedReferenceCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def actualOldNativeCartanAxis432(s:ℝ):Fin 3→ℝ:=fun c=>if c=2 then s else 0
def actualOldNativeCartanExp432(s:ℝ):SU2:=actualFrameExpGroup (actualOldNativeCartanAxis432 s)

theorem actualOldNativeCartanExpMatrix432(s:ℝ):
    fundamental (actualOldNativeCartanExp432 s)=quat (Real.cos s) (Real.sin s) 0 0:=by
  unfold actualOldNativeCartanExp432
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  have hs:(∑a,actualOldNativeCartanAxis432 s a^2)=s^2:=by
    simp [actualOldNativeCartanAxis432,Fin.sum_univ_three]
  rw [hs,actualFrameCosSquareEval]
  simp only [actualOldNativeCartanAxis432]
  norm_num
  by_cases h:s=0
  · simp [h,actualFrameSincZero]
  · rw [actualFrameSincSquareEval s h,div_mul_cancel₀ _ h]
    rw [if_neg (by decide : (1:Fin 3)≠2),if_neg (by decide : (0:Fin 3)≠2)]

theorem actualOldNativeCartanExpAdd432(s t:ℝ):
    actualOldNativeCartanExp432 (s+t)=actualOldNativeCartanExp432 s*actualOldNativeCartanExp432 t:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualOldNativeCartanExp432 (s+t))=
    fundamental (actualOldNativeCartanExp432 s*actualOldNativeCartanExp432 t)
  rw [fund_mul,actualOldNativeCartanExpMatrix432,actualOldNativeCartanExpMatrix432,actualOldNativeCartanExpMatrix432]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quat,Matrix.mul_apply,Fin.sum_univ_two,Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

theorem actualOldNativeCartanExpZero432:actualOldNativeCartanExp432 0=1:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualOldNativeCartanExp432 0)=fundamental (1:SU2)
  rw [actualOldNativeCartanExpMatrix432]
  change quat (Real.cos 0) (Real.sin 0) 0 0=(1:Mat2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat,Matrix.one_apply]

theorem actualOldNativeCartanExpNeg432(s:ℝ):
    actualOldNativeCartanExp432 (-s)=(actualOldNativeCartanExp432 s)⁻¹:=by
  have h:=actualOldNativeCartanExpAdd432 (-s) s
  rw [neg_add_cancel,actualOldNativeCartanExpZero432] at h
  calc
    _=actualOldNativeCartanExp432 (-s)*(actualOldNativeCartanExp432 s*(actualOldNativeCartanExp432 s)⁻¹):=by rw [mul_inv_cancel,mul_one]
    _=(actualOldNativeCartanExp432 (-s)*actualOldNativeCartanExp432 s)*(actualOldNativeCartanExp432 s)⁻¹:=by rw [mul_assoc]
    _=_:=by rw [←h,one_mul]

variable {n:ℕ}[NeZero n]
def actualOldNativeCartanInsertedField432(A:Cochain n)(t:ℝ):Config n:=
  fun e=>actualOldNativeCartanExp432 (t*A e)
def actualOldNativeCartanGaugeFrame432(φ:Site n→ℝ)(t:ℝ):Site n→SU2:=
  fun x=>actualOldNativeCartanExp432 (-t*φ x)

/-- Exact original physical Cartan exponential field, with the native
gradient = advance minus source. The minus sign in the gauge frame
therefore gives precisely A+gradient φ. No Taylor remainder. -/
theorem actualOldNativeCartanFieldGradientGauge432(A:Cochain n)(φ:Site n→ℝ)(t:ℝ):
    actualOldNativeCartanInsertedField432 (A+gradient φ) t=
      gaugeFrame (actualOldNativeCartanGaugeFrame432 φ t) (actualOldNativeCartanInsertedField432 A t):=by
  funext e
  unfold actualOldNativeCartanInsertedField432 actualOldNativeCartanGaugeFrame432 gradient gaugeFrame
  simp only [Pi.add_apply,←actualOldNativeCartanExpNeg432,←actualOldNativeCartanExpAdd432]
  congr 1
  ring

theorem actualOldNativeCartanSignedPathGradientGauge432(A:Cochain n)(φ:Site n→ℝ)(t:ℝ)
    (x:Site n)(p:List Step):
    signedTransport (actualOldNativeCartanInsertedField432 (A+gradient φ) t) x p=
      actualOldNativeCartanExp432 (-t*φ x)*
      signedTransport (actualOldNativeCartanInsertedField432 A t) x p*
      actualOldNativeCartanExp432 (t*φ (endSigned x p)):=by
  rw [actualOldNativeCartanFieldGradientGauge432,XuGap.ActualRepairedGaugeFrame851.gaugeFrameRoute]
  unfold actualOldNativeCartanGaugeFrame432
  rw [←actualOldNativeCartanExpNeg432]
  congr 1
  ring


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCartanExpMatrix432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCartanExpAdd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCartanFieldGradientGauge432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCartanSignedPathGradientGauge432
