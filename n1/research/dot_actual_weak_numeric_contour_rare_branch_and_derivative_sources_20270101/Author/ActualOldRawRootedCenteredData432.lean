import ActualOldRawRootedSineStationaryRead432
import ActualOldNativeCenteredForestCore432
import ActualOldUncutCenteredPhysicalLinearRead432

/-! Exact ordinary old stationary patch data from the SAME physical
T identity geometry and chosen preliminary order. The only choice
in the generic stationary constructor is its lifted member:
literal original lift injectivity forces the already recorded member.
No second numerical frame fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable (cutC:Paper.Lattice M)

def actualOldCenteredSharedPatchOrder432(y:Paper.Lattice M):FrameOrder:=
  P.order ((siteEquiv M cutC).symm (y+actualCenteredCoarseShift M cutC))

def actualOldCenteredSharedCover432:
    ∀d:ActualFirstVariableOffsetChoice step.L step.J,∃i:I,
      P.lift i=actualFirstVariableOffset step.L step.J d:=
  fun d=>⟨P.member d,P.memberLift d⟩

def actualOldCenteredSharedStationaryData432:
    ActualOrdinaryStationaryPredictorData N M step.L step.J I:=
  actualOrdinaryPredictorDataFromPatches step hNM cutC P.lift P.r0
    (actualOldCenteredSharedPatchOrder432 T cutC) (actualOldCenteredSharedCover432 T)

theorem actualOldNativeCenteredCoarseReadInv432(y:Site M.val):
    (siteEquiv M cutC).symm
      (actualCenteredCoarseCoord M cutC (siteEquiv M cutC y)+actualCenteredCoarseShift M cutC)=y:=by
  unfold actualCenteredCoarseCoord
  rw [sub_add_cancel,(siteEquiv M cutC).symm_apply_apply]

theorem actualOldCenteredCoarseAdvance432(y:Site M.val)(i:Fin 4):
    actualCenteredCoarseCoord M cutC (siteEquiv M cutC (advance y i))=
      actualCenteredCoarseCoord M cutC (siteEquiv M cutC y)+Paper.unitStep i:=by
  simp_rw [actualOldCenteredCoarseSiteRead432]
  funext j
  change actualOldNativeCoord432 (advance y i) j=actualOldNativeCoord432 y j+Paper.unitStep i j
  rw [actualOldNativeCoordAdvance432]
  by_cases h:j=i <;> simp [Paper.unitStep,h,eq_comm]

theorem actualOldCenteredStationaryRecordQ1Eq432
    (hinj:Function.Injective P.lift)(A:FirstStationaryPotential N)(e:Link M.val)(c:Fin 3):
    let data:=actualOldCenteredSharedStationaryData432 T cutC
    let D:=T.bond actualFirstIdentityChannel432 e
    actualOrdinaryStationaryQ1 step data cutF A
      ((actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1),e.2),c)=
      actualFirstRecordRootedBondLinear432 D
        (fun f=>actualOrdinaryNativeStationaryPotential step.L cutF A (f,c)):=by
  dsimp only
  let D:=T.bond actualFirstIdentityChannel432 e
  let y:=actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1)
  let data:=actualOldCenteredSharedStationaryData432 T cutC
  have hL:data.patch y=actualOrderedFrameTable D.rootL D.lift D.σL:=by
    unfold data actualOldCenteredSharedStationaryData432 actualOrdinaryPredictorDataFromPatches
      actualOrdinaryNativeRoot actualOldCenteredSharedPatchOrder432 D
      ActualOldOrdinarySharedReferenceTable432.bond actualFirstSharedSiteBondRecord432
    rw [actualOldNativeCenteredCoarseReadInv432]
  have hR:data.patch (y+Paper.unitStep e.2)=actualOrderedFrameTable D.rootR D.lift D.σR:=by
    rw [←actualOldCenteredCoarseAdvance432 cutC]
    unfold data actualOldCenteredSharedStationaryData432 actualOrdinaryPredictorDataFromPatches
      actualOrdinaryNativeRoot actualOldCenteredSharedPatchOrder432 D
      ActualOldOrdinarySharedReferenceTable432.bond actualFirstSharedSiteBondRecord432
    rw [actualOldNativeCenteredCoarseReadInv432]
  have hB:data.bonds (y,e.2)=actualFirstTableStationaryRoster432 step D:=by
    apply ActualOrdinaryBondStationaryRoster.ext
    · rfl
    · rfl
    · rfl
    · funext d
      apply hinj
      exact (actualOrdinaryBondRosterFromLifts_left step.L step.J e.2 P.r0 P.r0 P.lift P.lift
        (actualOldCenteredSharedCover432 T) (actualOldCenteredSharedCover432 T) d).trans
        (P.memberLift d).symm
    · funext d
      apply hinj
      exact (actualOrdinaryBondRosterFromLifts_right step.L step.J e.2 P.r0 P.r0 P.lift P.lift
        (actualOldCenteredSharedCover432 T) (actualOldCenteredSharedCover432 T) d).trans
        (P.memberLift d).symm
  change actualOrdinaryPredictorK1 step.L step.J (data.patch y)
    (data.patch (y+Paper.unitStep e.2)) (data.bonds (y,e.2))
    (actualOrdinaryNativeStationaryPotential step.L cutF A) c=_
  rw [hL,hR,hB]
  exact actualFirstRecordStationaryK1Rooted432 step D _ c

end
end Step17Source.Occupied.Marked
