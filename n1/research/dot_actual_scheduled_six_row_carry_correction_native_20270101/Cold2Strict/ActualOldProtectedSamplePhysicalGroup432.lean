import ActualOldCompactBasedPairWeakReads432
import ActualOldCompactFrameAnalyticCost432
import ActualOldProtectedConnectorMeanGauge432

/-! Literal original full J-fold protected connector sample at
zero physical strike as compact group product, with the actual
two root frames and true reverse stored route. No alternate Q. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldProtectedPhysicalSampleGroup432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J):SU2:=
  let x:=D.member d
  let pL:=actualOrderedLiftRoute D.σL (D.lift x)
  let pR:=actualOrderedLiftRoute D.σR (D.lift x)
  let pM:=List.replicate L (.inl D.axis : Step)
  (actualFrameExpGroup (fun c=>-D.zL (D.r0,c))*actualFrameExpGroup (fun c=>D.zL (x,c))*
      signedTransport U D.rootL pL)*
    signedTransport U (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) pM*
    (signedTransport U (endSigned D.rootR pR) (reverseGaugeRoute pR)*
      actualFrameExpGroup (fun c=>-D.zR (x,c))*actualFrameExpGroup (fun c=>D.zR (D.r0,c)))

theorem actualOldProtectedPhysicalSampleGroupRead432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J):
    fundamental (actualOldProtectedPhysicalSampleGroup432 N U D d)=
      actualFirstProtectedRootFrameMatrix432 U D.rootL D.lift D.σL 0 D.zL D.r0 (D.member d)*
      actualFramePathMatrix U 0 (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl D.axis))*
      actualFirstProtectedRootFrameInverse432 U D.rootR D.lift D.σR 0 D.zR D.r0 (D.member d):=by
  unfold actualOldProtectedPhysicalSampleGroup432 actualFirstProtectedRootFrameMatrix432
    actualFirstProtectedRootFrameInverse432
  dsimp
  simp only [fund_mul,actualFrameExpGroupMatrix,←actualOldFramePathGroupAtZero432,
    actualFramePathGroupRead432]

theorem actualOldProtectedPhysicalSampleChord432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J)
    (εZ εU:ℝ)
    (hZL:∀x:I,chord (actualFrameExpGroup (fun c=>D.zL (x,c)))≤εZ)
    (hZR:∀x:I,chord (actualFrameExpGroup (fun c=>D.zR (x,c)))≤εZ)
    (hL:∀e∈routeStoredLinks D.rootL (actualOrderedLiftRoute D.σL (D.lift (D.member d))),chord (U e)≤εU)
    (hM:∀e∈routeStoredLinks (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl D.axis)),chord (U e)≤εU)
    (hR:∀e∈routeStoredLinks (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
      (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))),chord (U e)≤εU):
    chord (actualOldProtectedPhysicalSampleGroup432 N U D d)≤4*εZ+
      (((actualOrderedLiftRoute D.σL (D.lift (D.member d))).length:ℝ)+L+
        (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))).length)*εU:=by
  let x:=D.member d
  let A:=actualFrameExpGroup (fun c=>-D.zL (D.r0,c))
  let B:=actualFrameExpGroup (fun c=>D.zL (x,c))
  let C:=signedTransport U D.rootL (actualOrderedLiftRoute D.σL (D.lift x))
  let P:=signedTransport U (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
    (List.replicate L (.inl D.axis))
  let Q:=signedTransport U (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift x)))
    (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift x)))
  let F:=actualFrameExpGroup (fun c=>-D.zR (x,c))
  let G:=actualFrameExpGroup (fun c=>D.zR (D.r0,c))
  have hA:chord A≤εZ:=by dsimp [A];rw [actualOldFrameExpGroupNegInv432,chordInv];exact hZL _
  have hB:chord B≤εZ:=hZL _
  have hF:chord F≤εZ:=by dsimp [F];rw [actualOldFrameExpGroupNegInv432,chordInv];exact hZR _
  have hG:chord G≤εZ:=hZR _
  have hC:=actualOldNativeLocalPathChord432 U D.rootL (actualOrderedLiftRoute D.σL (D.lift x)) εU hL
  have hP:=actualOldNativeLocalPathChord432 U (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
    (List.replicate L (.inl D.axis)) εU hM
  have hQ:=actualOldNativeLocalPathChord432 U (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift x)))
    (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift x))) εU hR
  simp only [List.length_replicate] at hP
  change chord ((A*B*C)*P*(Q*F*G))≤_
  have hc0:=nativeChordMul A B
  have hc1:=nativeChordMul (A*B) C
  have hc2:=nativeChordMul (A*B*C) P
  have hc3:=nativeChordMul Q F
  have hc4:=nativeChordMul (Q*F) G
  have hc5:=nativeChordMul ((A*B*C)*P) (Q*F*G)
  change chord C≤_ at hC
  change chord P≤_ at hP
  change chord Q≤_ at hQ
  linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedPhysicalSampleChord432
