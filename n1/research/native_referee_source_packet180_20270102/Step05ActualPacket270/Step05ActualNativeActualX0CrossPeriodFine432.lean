import Step05ActualNativeX0ActualGaugeCellFineColumn432

/-! Two actual original physical periods with the same literal
registered lift and member table: the real selected flat X0 fine
column is exactly the same at fixed lifted gauge row and marked
fine link. No independent local matrix comparison is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M N' M':ℕ+}
local instance xCrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance xCrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance xCrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance xCrossM':NeZero M'.val:=⟨M'.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (T':ActualFirstSharedProtectedSiteTable432 N' M' step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance xCrossDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (aD:Site M.val→TagA→I×FrameOrder)(mD:Link M.val→TagB→I)(dD:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (aD':Site M'.val→TagA→I×FrameOrder)(mD':Link M'.val→TagB→I)(dD':Link M'.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T aD mD dD δF δQ Cn
local notation "G'"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM') T' aD' mD' dD' δF δQ Cn
local notation "V"=>actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
local notation "V'"=>actualOldPhysicalInsertedField432 (fun (_:Link N'.val)=>(1:SU2))

theorem rawTopNativeActualX0CrossPeriodFine432(rad:ℝ)
    (ψ:Site M.val→ActualFrameInput N.val→(Fin 3→ℝ))
    (ψ':Site M'.val→ActualFrameInput N'.val→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (hψ0':∀y,ψ' y 0=0)(hψ':∀y,ContDiffAt ℝ ⊤ (ψ' y) 0)
    (he:∀ᶠ a in 𝓝 (0:ActualFrameInput N.val),∀y,
      rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (he':∀ᶠ a in 𝓝 (0:ActualFrameInput N'.val),∀y,
      rawTopOriginalCenter432 G' rad (V' a) y=actualFrameExpGroup (ψ' y a)∧
      rawTopOriginalCenterCondition432 G' rad (V' a) y (rawTopOriginalCenter432 G' rad (V' a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)(hLen':∀y i j o,((G').pairPath y i j o).length≤K)
    (hParent:∀x:Site N.val,∃!j:I,(G).site (rawTopOriginalJointParent432 N M step x) j=x)
    (hParent':∀x:Site N'.val,∃!j:I,(G').site (rawTopOriginalJointParent432 N' M' step x) j=x)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),mD e (dD e d)=T.member d)
    (hMember':∀e:Link M'.val,∀d:Fin step.J→(Fin 4→Fin step.L),mD' e (dD' e d)=T'.member d)
    (hLift:T.lift=T'.lift)(hInj:Function.Injective T.lift)
    (P:ℕ)(hn:2*P<N.val)(hm:2*P<N'.val)
    (y0:LiftVector)(r:MidResidue step.L)(c:Fin 3)(q:RawTopNativeLiftedJetSlot432)
    (hq:∀j,|q.1.1 j|≤(P:ℤ))(i:I)(hi:T.lift i=actualCenteredMidResidue step.L r)
    (hDesc:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
      (rawTopNativeLiftedPathEnd432 (fun t=>(step.L:ℤ)*y0 t) (canonicalRoute (T.lift i)))
        (actualOrderedLiftRoute o (T.lift j-T.lift i)),∀k,|d.1.1 k|≤(P:ℤ)):
    let E:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM)
    let E':=rawTopNativeGaugeCellEquiv432 (hNM:=hNM')
    rawTopOriginalX0432 N M G rad step
      (E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0),r,c)) (.inl (rawTopNativePeriodizeLiftJet432 (n:=N.val) q))=
    rawTopOriginalX0432 N' M' G' rad step
      (E'.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M'.val) y0),r,c)) (.inl (rawTopNativePeriodizeLiftJet432 (n:=N'.val) q)):=by
  intro E E'
  have hmemb:=rawTopNativeCrossPeriodTableMember432 T T' hLift hInj
  have hi':T'.lift i=actualCenteredMidResidue step.L r:=by rw [←hLift];exact hi
  have ha:=rawTopNativeX0ActualGaugeCellFineColumn432 (hNM:=hNM) T aD mD dD δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen
    y0 r c q i hi hParent hMember
  have hb:=rawTopNativeX0ActualGaugeCellFineColumn432 (hNM:=hNM') T' aD' mD' dD' δF δQ Cn rad ψ' hψ0' hψ' he' hδ hsmall K hLen'
    y0 r c q i hi' hParent' hMember'
  rw [ha,hb]
  rw [←hLift,←hmemb]
  exact rawTopNativeCanonicalX0FineColumnPeriod432 P hn hm q hq (fun t=>(step.L:ℤ)*y0 t) T.lift i c T.member hDesc
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualX0CrossPeriodFine432
