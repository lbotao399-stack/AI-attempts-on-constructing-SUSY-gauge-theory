import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualOldRawTaggedBoxL1_432

/-! Original same actual shared reference table's **geometry**
is the raw predictor's rectangular patch, not its numerical
minimizing frame. Genuine lifted completeness plus injectivity
supplies a finite patch-member bijection; actual centered
J-fold decoder member then gives exact same sample index.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift

def actualOldRawSharedRectIndex432(p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧
      Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))(i:It):ActualOldFramePatchIndex432 p:=
  fun j=>⟨(Lift i j+(((p-1)/2:ℕ):ℤ)).toNat,by
    obtain ⟨hl,hu⟩:=hinside i j
    omega⟩

theorem actualOldRawSharedRectOffset432(p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧
      Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))(i:It):
    actualOldFramePatchOffset432 p (actualOldRawSharedRectIndex432 T p hp hinside i)=Lift i:=by
  funext j
  obtain ⟨hl,hu⟩:=hinside i j
  unfold actualOldFramePatchOffset432 actualOldRawSharedRectIndex432
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem actualOldFramePatchOffsetInjective432(p:ℕ):
    Function.Injective (actualOldFramePatchOffset432 p):=by
  intro x y h
  funext j
  apply Fin.ext
  have h':=((congrFun h j))
  unfold actualOldFramePatchOffset432 at h'
  omega

def actualOldRawSharedRectEquiv432(p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧
      Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
    (hLift:Function.Injective Lift)
    (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:It,Lift i=actualOldFramePatchOffset432 p x):
    It≃ActualOldFramePatchIndex432 p:=
  Equiv.ofBijective (actualOldRawSharedRectIndex432 T p hp hinside) (by
    constructor
    · intro i j h
      apply hLift
      rw [←actualOldRawSharedRectOffset432 T p hp hinside i,
        ←actualOldRawSharedRectOffset432 T p hp hinside j,h]
    · intro x
      obtain ⟨i,hi⟩:=hcomplete x
      refine ⟨i,actualOldFramePatchOffsetInjective432 p ?_⟩
      rw [actualOldRawSharedRectOffset432 T p hp hinside i,hi])

/-- Same true copied patch geometry for the actual RawGeo site
read. Full rectangular patch membership remains a literal
source receipt, not inferred from arbitrary lift injection. -/
theorem actualOldRawSharedRectEquivSite432
    (p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧ Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
    (hLift:Function.Injective Lift)
    (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:It,Lift i=actualOldFramePatchOffset432 p x)
    (y:Site M.val)(i:It):
    endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift i))=
      actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p
        (actualOldRawSharedRectEquiv432 T p hp hinside hLift hcomplete i):=by
  unfold actualOldFramePatchSite432
  change _=endSigned _ (canonicalRoute (actualOldFramePatchOffset432 p
    (actualOldRawSharedRectIndex432 T p hp hinside i)))
  rw [actualOldRawSharedRectOffset432]

/-- Actual selected offset label's member must be the actual
same lifted J-fold sum. Once its original decoder receipt is
supplied, rectangular sample reentry follows uniquely. -/
theorem actualOldRawSharedRectEquivMember432
    (p:ℕ)(hp:0<p)
    (hinside:∀i j,-(((p-1)/2:ℕ):ℤ)≤Lift i j ∧ Lift i j+(((p-1)/2:ℕ):ℤ)<(p:ℤ))
    (hLift:Function.Injective Lift)
    (hcomplete:∀x:ActualOldFramePatchIndex432 p,∃i:It,Lift i=actualOldFramePatchOffset432 p x)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (d:ActualOldOffsetChoice432 step.L step.J)(i:It)
    (hmember:Lift i=actualOldOrderedOffset432 step.L step.J d):
    actualOldRawSharedRectEquiv432 T p hp hinside hLift hcomplete i=
      actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d:=by
  apply actualOldFramePatchOffsetInjective432 p
  change actualOldFramePatchOffset432 p (actualOldRawSharedRectIndex432 T p hp hinside i)=_
  rw [actualOldRawSharedRectOffset432,actualOldSamplePatchOffset432,hmember]

end Step17Source.Occupied.Marked
