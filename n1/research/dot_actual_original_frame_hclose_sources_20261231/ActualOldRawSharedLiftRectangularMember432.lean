import ActualOldRawSharedLiftRectangularPatch432
import ActualFirstVariableSameXBank432

/-! Literal original held raw decoder member reentry. The
existing ordered centered sample in the actual shared copied
table and the old selected endpoint patch use identical
integer sums (not an approximation or a law substitution).
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualReplicaParent851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩

theorem actualOldOrderedOffsetSameVariable432(L J:ℕ)(d:ActualOldOffsetChoice432 L J):
    actualOldOrderedOffset432 L J d=actualFirstVariableOffset L J d:=rfl

theorem actualOldRawSharedRectangularMember432
    {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→It×FrameOrder)
    (member:Link M.val→TagB→It)
    (decode:Link M.val→(Fin step.J→Box)→TagB)
    (δF δQ Cn:ℝ)
    (p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧ Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
    (hLift:Function.Injective Lift)
    (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:It,Lift i=actualOldFramePatchOffset432 p x)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,Lift (member e (decode e d))=actualFirstVariableOffset step.L step.J d):
    let G:=actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
    let eP:=actualOldRawSharedRectEquiv432 T p hp hinside hLift hcomplete
    (∀y x,G.site y x=actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP x)) ∧
    (∀e d,eP (G.sampleLeft e (G.decode e d))=
      actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d ∧
      eP (G.sampleRight e (G.decode e d))=
      actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d):=by
  dsimp only
  constructor
  · intro y i
    exact actualOldRawSharedRectEquivSite432 T p hp hinside hLift hcomplete y i
  · intro e d
    have h:=actualOldRawSharedRectEquivMember432 T p hp hinside hLift hcomplete hodd hcap
      d (member e (decode e d)) (by rw [actualOldOrderedOffsetSameVariable432]; exact hMember e d)
    exact ⟨h,h⟩

end Step17Source.Occupied.Marked
