import ActualOldRawBondPhysicalSineJetAndChord432
import ActualOldRawTaggedCommonFrameChord432
import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualFirstRecordStationaryK1Rooted432

/-! Actual raw tagged predictor's linear sine response uses the
same true T.identity protected record's flat rooted K1. The tag
pushforward is disintegrated only as a finite sum of actual ordered
J draws. No numerical copied root z or separate fit is substituted.
A local zero extension agrees on the actual complete route read. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldSignedLinearReadAgree432(a b:Cochain N.val)(x:Site N.val)(p:List Step)
    (h:∀e∈actualRouteReads x p,a e=b e):
    sumSigned a x p=sumSigned b x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [sumSigned]
    rw [ih (stepEnd x s) (fun e he=>h e (by simp [actualRouteReads,he]))]
    congr 1
    cases s with
    | inl i=>exact h (x,i) (by simp [actualRouteReads])
    | inr i=>simp [stepVal,h (retreat x i,i) (by simp [actualRouteReads])]

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn

theorem actualOldRawRootedSineRecordLinear432(U:Config N.val)(e:Link M.val)(c:Fin 3)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d):
    actualOldRawRootedBondSineResponse432 G U e c=
      actualFirstRecordRootedBondLinear432 (T.bond actualFirstIdentityChannel432 e)
        (fun f=>curvature (U f) c):=by
  unfold actualOldRawRootedBondSineResponse432 rootedBond actualFirstRecordRootedBondLinear432
  rw [actualOldRawTaggedBondPushSum432]
  apply Finset.sum_congr rfl
  intro d _
  unfold actualOldUniformReference432
  rw [show Fintype.card (ActualFirstVariableOffsetChoice step.L step.J)=step.L^(4*step.J) by
    simp [ActualFirstVariableOffsetChoice,Fintype.card_pi,pow_mul]]
  simp [G,actualOldRawSharedLiftPredictorGeometry432,actualOrderedFrameTable,
    ActualOldOrdinarySharedReferenceTable432.bond,actualFirstSharedSiteBondRecord432,
    hMember,actualOldUniformReference432,Fintype.card_perm]

theorem actualOldRawRootedSineStationaryK1Eq432(U:Config N.val)(e:Link M.val)(c:Fin 3)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d):
    let D:=T.bond actualFirstIdentityChannel432 e
    actualOldRawRootedBondSineResponse432 G U e c=
      actualOrdinaryPredictorK1 step.L step.J
        (actualOrderedFrameTable D.rootL D.lift D.σL)
        (actualOrderedFrameTable D.rootR D.lift D.σR)
        (actualFirstTableStationaryRoster432 step D)
        (fun f=>curvature (U f.1) f.2) c:=by
  dsimp only
  rw [actualOldRawRootedSineRecordLinear432 T axialDecode member decode δF δQ Cn U e c hMember]
  exact (actualFirstRecordStationaryK1Rooted432 step _ _ c).symm

/-- Equality of the literal two endpoint protected record
rootedBond on all actual ordered pair and straight route reads,
even for distinct global cochains. -/
theorem actualOldRootedRecordCompleteLinearReadEq432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)(a b:Cochain N.val)
    (hL:∀i j o,∀e∈actualRouteReads
      ((actualOrderedFrameTable D.rootL D.lift D.σL).site i)
      ((actualOrderedFrameTable D.rootL D.lift D.σL).pair i j o),a e=b e)
    (hR:∀i j o,∀e∈actualRouteReads
      ((actualOrderedFrameTable D.rootR D.lift D.σR).site i)
      ((actualOrderedFrameTable D.rootR D.lift D.σR).pair i j o),a e=b e)
    (hS:∀d:ActualFirstVariableOffsetChoice step.L step.J,∀e∈actualRouteReads
      ((actualOrderedFrameTable D.rootL D.lift D.σL).site (D.member d))
      (List.replicate step.L (.inl D.axis)),a e=b e):
    actualFirstRecordRootedBondLinear432 D a=actualFirstRecordRootedBondLinear432 D b:=by
  unfold actualFirstRecordRootedBondLinear432 rootedBond
  apply Finset.sum_congr rfl
  intro d _
  unfold frameResponse
  simp_rw [actualOldSignedLinearReadAgree432 a b _ _ (hL _ _ _),
    actualOldSignedLinearReadAgree432 a b _ _ (hR _ _ _),
    actualOldSignedLinearReadAgree432 a b _ _ (hS d)]

end
end Step17Source.Occupied.Marked
