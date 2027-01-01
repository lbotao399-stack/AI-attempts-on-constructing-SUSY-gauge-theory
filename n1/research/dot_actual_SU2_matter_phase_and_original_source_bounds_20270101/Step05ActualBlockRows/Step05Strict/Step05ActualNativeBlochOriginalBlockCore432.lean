import ActualOldNativeRawSharedSiteGeometry432
import Step05ActualNativeBlochPhysicalRead432
import Step05ReboundOriginalJointTotalFrameCore432

/-! Original joint physical tangent reindexed by the actual
centered physical cell and coarse frame coordinate, per color.
The block operator is exactly the physical curl and true ordered
centered noise line, including the actual center seam. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "L"=>step.L
local notation "C"=>(((step.L-1)/2:ℕ):ℤ)
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "F"=>rawTopNativeBlochCellField432 L step.hL hNM
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
local notation "root"=>fineCenter step.L step.hL hNM

def rawTopNativeBlockOfJoint432(p:Y)(c:Fin 3)
    (y:RawTopCoarseFourierSite432 M.val)(i:RawTopBlochSlot432 L):ℂ:=
  match i with
  | .inl (r,j)=>F (fun x=>(p (.inl ((x,j),c)):ℂ)) y r
  | .inr _=>p (.inr ((E).symm y,c))

def rawTopNativeBlockActualOffset432 (d:D):RawTopBlochCoord432:=fun i=>T.lift (T.member d) i+C

theorem rawTopNativeBlockActualOffsetEq432(d:D):
    rawTopNativeBlockActualOffset432 T d=(fun i=>actualFirstVariableOffset step.L step.J d i+C):=by
  unfold rawTopNativeBlockActualOffset432
  rw [T.memberLift]

theorem rawTopNativeBlockFinePhysical432(p:Y)(c:Fin 3)(y:Site M.val)(z:LiftVector)(j:Fin 4):
    rawTopNativeBlockFine432 L step.hL (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c)
      (fun i=>z i+C) j (E y)=
      (p (.inl (((endSigned (root y) (canonicalRoute z)),j),c)):ℂ):=by
  unfold rawTopNativeBlockFine432
  change rawTopBlochShiftedCell432 L step.hL (F (fun x=>(p (.inl ((x,j),c)):ℂ)))
      (fun i=>z i+C) (E y)=_
  symm
  exact rawTopNativeBlochActualCellRead432 L step.hL hNM (fun x=>(p (.inl ((x,j),c)):ℂ)) y z
    (endSigned (root y) (canonicalRoute z)) (rawTopNativeBlochRootCoord432 L step.hL hNM y z)

theorem rawTopNativeBlockCurlPhysical432(p:Y)(c:Fin 3)(y:Site M.val)(r:RawTopBlochCell432 L)(i j:Fin 4):
    rawTopNativeBlockRead432 L step.hL (rawTopNativeBlockActualOffset432 T)
      (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) (E y) (.inl (r,i,j))=
      (curl (fun l=>p (.inl (l,c))) ((cell).symm (y,r)) i j:ℂ):=by
  let z:=fun k:Fin 4=>((r k).val:ℤ)-C
  have he:(fun k=>z k+C)=rawTopBlochCellEmbed432 r:=by
    funext k;unfold z rawTopBlochCellEmbed432;ring
  have hes(d:Fin 4):(fun k=>rawTopBlochShift432 z d 1 k+C)=rawTopBlochShift432 (rawTopBlochCellEmbed432 r) d 1:=by
    funext k;unfold rawTopBlochShift432 z rawTopBlochCellEmbed432;ring
  unfold rawTopNativeBlockRead432
  dsimp only
  simp_rw [←hes,←he]
  simp_rw [rawTopNativeBlockFinePhysical432 (hNM:=hNM) p c y]
  rw [rawTopNativeBlochCellRoot432 L step.hL hNM y r]
  simp [curl,z,rawTopNativeBlochRootAdvance432 L step.hL hNM]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockCurlPhysical432
