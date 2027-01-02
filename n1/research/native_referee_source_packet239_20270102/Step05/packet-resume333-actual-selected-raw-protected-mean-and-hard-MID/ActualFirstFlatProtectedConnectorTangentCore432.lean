import ActualFirstFlatRootFrameTangentCore432
import ActualFirstFrameFlatVelocityCore432
import ActualProtectedRecordRootedLinearCore432
import ActualFirstFlatMeanNormalizationCore432

/-! True original B7 direct connector, arbitrary physical cochain,
same actual protected record. No alternative stationary Q1 matrix. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldFlatRootFrameResponse432
    (W:ActualFramePairRoutes N.val I FrameOrder)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput N.val)(r0 x:I)(c:Fin 3)(hroot:W.preliminary r0=[]):
    actualOldFlatRootFrameTangent432 W r0 x A
      (actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A) c=
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) x-
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) r0:=by
  rw [actualOldFrameFlatVelocity432 N W C]
  simpa [actualOldFlatRootFrameTangent432,Pi.neg_apply,hroot,sumSigned] using
    actualFramePairInputMeanRootedResponse432 W C A r0 x c

def actualOldFlatProtectedSample432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(d:ActualFirstVariableOffsetChoice L J)(t:ℝ):Mat2:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  actualOldFlatRootFrameGerm432 WL D.r0 (D.member d) A
     (actualFirstReferenceFrameVelocity432 N (fun _=>1) WL 0 A) t*
  actualFramePathMatrix (fun _=>1) (t • A)
     (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
     (List.replicate L (.inl D.axis))*
  actualOldFlatRootInverseGerm432 WR D.r0 (D.member d) A
     (actualFirstReferenceFrameVelocity432 N (fun _=>1) WR 0 A) t

def actualOldFlatProtectedSampleResponse432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(d:ActualFirstVariableOffsetChoice L J):Fin 3→ℝ:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  fun c=>(frameResponse WL.site WL.pair WL.weight (fun e=>A (e,c)) (D.member d)-
      frameResponse WL.site WL.pair WL.weight (fun e=>A (e,c)) D.r0)+
      sumSigned (fun e=>A (e,c)) (WL.site (D.member d)) (List.replicate L (.inl D.axis))-
      (frameResponse WR.site WR.pair WR.weight (fun e=>A (e,c)) (D.member d)-
      frameResponse WR.site WR.pair WR.weight (fun e=>A (e,c)) D.r0)

theorem actualOldFlatProtectedSampleZero432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(d:ActualFirstVariableOffsetChoice L J):
    actualOldFlatProtectedSample432 N D A d 0=1:=by
  unfold actualOldFlatProtectedSample432
  dsimp only
  rw [actualOldFlatRootFrameGermZero432,actualOldFlatRootInverseGermZero432,
    actualFrameFlatPathAtZero432,one_mul,mul_one]

theorem actualOldFlatProtectedSampleEntryTangent432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:ActualFrameInput N.val)(d:ActualFirstVariableOffsetChoice L J)(i j:Fin 2):
    HasDerivAt (fun t=>actualOldFlatProtectedSample432 N D A d t i j)
      (actualFrameLie (actualOldFlatProtectedSampleResponse432 N D A d) i j) 0:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=actualFirstReferenceFrameVelocity432 N (fun _=>1) WL 0 A
  let vR:=actualFirstReferenceFrameVelocity432 N (fun _=>1) WR 0 A
  let F:=fun t=>actualOldFlatRootFrameGerm432 WL D.r0 (D.member d) A vL t
  let G:=fun t=>actualOldFlatRootInverseGerm432 WR D.r0 (D.member d) A vR t
  let x:=endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))
  let p:List Step:=List.replicate L (.inl D.axis)
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A) x p
  have hF:F 0=1:=actualOldFlatRootFrameGermZero432 WL _ _ A vL
  have hG:G 0=1:=actualOldFlatRootInverseGermZero432 WR _ _ A vR
  have hP:P 0=1:=actualFrameFlatPathAtZero432 A x p
  have hxy:WL.site (D.member d)=x:=by
    simp [WL,actualOrderedFrameTable,x,D.memberLift]
  have hFP:=actualFrameFlatMulTangent432 F P _ _ hF hP
    (actualOldFlatRootFrameGermTangent432 WL _ _ A vL)
    (actualFrameFlatPathTangent432 A x p)
  have hd:=actualFrameFlatMulTangent432 (fun t=>F t*P t) G _ _
    (by rw [hF,hP,one_mul]) hG hFP (actualOldFlatRootInverseGermTangent432 WR _ _ A vR) i j
  have hL:WL.preliminary D.r0=[]:=by simp [WL,actualOrderedFrameTable,D.rootLift,actualOrderedRouteSelf]
  have hR:WR.preliminary D.r0=[]:=by simp [WR,actualOrderedFrameTable,D.rootLift,actualOrderedRouteSelf]
  have hv: actualOldFlatProtectedSampleResponse432 N D A d=
      actualOldFlatRootFrameTangent432 WL D.r0 (D.member d) A vL+
        (fun c=>sumSigned (fun e=>A (e,c)) x p)-
      actualOldFlatRootFrameTangent432 WR D.r0 (D.member d) A vR:=by
    funext c
    change _ = _
    rw [Pi.sub_apply,Pi.add_apply,actualOldFlatRootFrameResponse432 N WL
      (actualOrderedFrameRouteCertificate D.rootL D.lift D.σL) A _ _ c hL,
      actualOldFlatRootFrameResponse432 N WR
      (actualOrderedFrameRouteCertificate D.rootR D.lift D.σR) A _ _ c hR]
    simp [actualOldFlatProtectedSampleResponse432,WL,WR,p,←hxy]
  rw [hv,sub_eq_add_neg,actualFrameLieAdd432,actualFrameLieAdd432]
  exact hd

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFlatProtectedSampleEntryTangent432
