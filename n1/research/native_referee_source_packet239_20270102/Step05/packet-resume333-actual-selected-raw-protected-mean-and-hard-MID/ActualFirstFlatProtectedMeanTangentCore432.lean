import ActualFirstFlatProtectedConnectorTangentCore432
import ActualFirstProtectedConnectorMeanCore432
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Exact original declaration subsection from ActualOldFlatProtectedMeanTangent432, coimport-safe with literal raw compact graph. -/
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


end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualOldFlatProtectedMeanEntryTangent432
