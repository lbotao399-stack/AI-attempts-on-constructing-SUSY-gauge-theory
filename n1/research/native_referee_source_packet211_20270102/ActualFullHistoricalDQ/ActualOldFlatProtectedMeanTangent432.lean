import ActualOldFlatProtectedConnectorTangent432
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact ordered J-fold mean at the original old stationary record,
actual right-trivial direct DQ on arbitrary physical input. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldFlatProtectedMean432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(t:ℝ):Mat2:=
  (1/(L:ℂ)^(4*J)) • ∑d:ActualFirstVariableOffsetChoice L J,actualOldFlatProtectedSample432 N D A d t

theorem actualOldFlatProtectedMeanEq432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(t:ℝ):
    actualOldFlatProtectedMean432 N D A t=
      actualFirstProtectedConnectorMean432 (fun _=>1) D.rootL D.rootR D.lift D.σL D.σR
        (t • A) (t • actualFirstReferenceFrameVelocity432 N (fun _=>1)
          (actualOrderedFrameTable D.rootL D.lift D.σL) 0 A)
        (t • actualFirstReferenceFrameVelocity432 N (fun _=>1)
          (actualOrderedFrameTable D.rootR D.lift D.σR) 0 A) D.r0 L J D.axis D.member:=rfl

theorem actualOldFlatProtectedMeanZero432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val):
    actualOldFlatProtectedMean432 N D A 0=1:=by
  unfold actualOldFlatProtectedMean432
  simp_rw [actualOldFlatProtectedSampleZero432]
  rw [Finset.sum_const,Finset.card_univ]
  have hc:Fintype.card (ActualFirstVariableOffsetChoice L J)=L^(4*J):=by
    simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul]
  rw [hc]
  have hh:(L:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hL
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  push_cast
  rw [one_div,inv_mul_cancel₀ (pow_ne_zero _ hh),one_smul]

theorem actualOldFlatProtectedMeanEntryTangent432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(i j:Fin 2):
    HasDerivAt (fun t=>actualOldFlatProtectedMean432 N D A t i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c))) i j) 0:=by
  have h:HasDerivAt (fun t:ℝ=>∑d:ActualFirstVariableOffsetChoice L J,
      actualOldFlatProtectedSample432 N D A d t i j)
      (∑d:ActualFirstVariableOffsetChoice L J,
      actualFrameLie (actualOldFlatProtectedSampleResponse432 N D A d) i j) 0:=by
    apply HasDerivAt.fun_sum
    intro d _
    exact actualOldFlatProtectedSampleEntryTangent432 N D A d i j
  have hd:=h.const_mul (1/(L:ℂ)^(4*J))
  have hv:(1/(L:ℂ)^(4*J))* ∑d:ActualFirstVariableOffsetChoice L J,
      actualFrameLie (actualOldFlatProtectedSampleResponse432 N D A d) i j=
      actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c))) i j:=by
    unfold actualFrameLie actualFirstRecordRootedBondLinear432 rootedBond
    simp only [actualOldFlatProtectedSampleResponse432, Matrix.sum_apply,Matrix.smul_apply,
      Complex.real_smul,smul_eq_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    push_cast
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hv] at hd
  simpa [actualOldFlatProtectedMean432,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hd

theorem actualFrameLieColorCoeffOld432(v:Fin 3→ℝ)(c:Fin 3):
    colorCoeff (actualFrameLie v) c=v c:=by
  unfold actualFrameLie
  rw [colorCoeff_sum]
  calc
    _=∑i:Fin 3,v i*(if c=i then 1 else 0):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [colorCoeff_smul,colorCoeff_basis]
    _=_:=by simp [mul_ite,eq_comm]

theorem actualOldDirectProtectedFlatRootedDQ432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (A:ActualFrameInput N.val)(c:Fin 3):
    colorCoeff (deriv (actualOldDirectProtectedGerm432 N (fun _=>1) D A) 0) c=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c)):=by
  let v:=fun c=>actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c))
  have he:actualOldDirectProtectedGerm432 N (fun _=>1) D A=
      fun t=>actualFirstProtectedNormalizedMean432 (actualOldFlatProtectedMean432 N D A t):=by
    funext t
    unfold actualOldDirectProtectedGerm432
    rw [hzL,hzR]
    dsimp only
    rw [zero_add,zero_add,actualOldFlatProtectedMeanEq432]
  have h:HasDerivAt (actualOldDirectProtectedGerm432 N (fun _=>1) D A) (actualFrameLie v) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    apply Asymptotics.isLittleOTVS_pi.mpr
    intro i
    apply Asymptotics.isLittleOTVS_pi.mpr
    intro j
    have hh:=actualOldFlatMeanNormalizationTangent432 (actualOldFlatProtectedMean432 N D A) v
      (actualOldFlatProtectedMeanZero432 N hL D A)
      (actualOldFlatProtectedMeanEntryTangent432 N D A) i j
    simpa [he,ContinuousLinearMap.toSpanSingleton_apply,Matrix.smul_apply] using hh.hasFDerivAt.isLittleOTVS
  unfold deriv
  rw [h.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,actualFrameLieColorCoeffOld432,v]
theorem actualOldDirectFlatPredictorMatrixOne432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0):
    actualOldDirectReferencePredictorMatrix432 N (fun _=>1) D=1:=by
  unfold actualOldDirectReferencePredictorMatrix432
  rw [hzL,hzR]
  have h:=actualOldFlatProtectedMeanEq432 N D (0:ActualFrameInput N.val) 0
  rw [actualOldFlatProtectedMeanZero432 N hL D 0,zero_smul,zero_smul,zero_smul] at h
  rw [←h]
  simp [actualFirstProtectedNormalizedMean432,Matrix.trace,Fin.sum_univ_two]

theorem actualOldDirectFlatMeasuredDQ432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (q:ActualOldDirectCol432 N)(c:Fin 3):
    actualOldDirectReferenceDQValue432 N (fun _=>1) D c q=
      actualFirstRecordRootedBondLinear432 D (fun e=>actualOldDirectFrameInput432 N q (e,c)):=by
  unfold actualOldDirectReferenceDQValue432
  rw [actualOldDirectReferenceGermEq432,actualOldDirectFlatPredictorMatrixOne432 N hL D hzL hzR,star_one,mul_one]
  exact actualOldDirectProtectedFlatRootedDQ432 N hL D hzL hzR (actualOldDirectFrameInput432 N q) c

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectProtectedFlatRootedDQ432

#print axioms Step17Source.Occupied.HardTwo.actualOldDirectFlatMeasuredDQ432
