import B7ActualOldSignedProjectedEndpointRead432
import B7ActualOldNoisePotentialRouteRadius432

/-! Actual identity-channel copied Qbar complete geometry at
its true PHYSICAL stored coarse predictor key, not raw tagged
Q and not the original row's signed key. Full native rooted
connector and pair prefix, all source endpoints.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairMarkComponents851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(hodd:2*((step.L-1)/2)=step.L-1)
local notation "par"=>nativeCenteredParent (m:=M.val) step.L
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "bound"=>16*P+2*step.L+1
local notation "idH"=>actualFirstIdentityChannel432
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldSignedDQCompleteProjectedRadius432(h:ActualFirstSignedChannel432)
    (b:Link M.val)(z:NativeSite M.val)
    (hz:z∈(actualOldPhysicalLinkEndpoints432 (T.physicalDQReads h b)).image par):
    nativeSupDist (actualOldNativeSignedCoord432 h (toNativeSite b.1)) z≤bound/step.L+1:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQReads at hz
  rw [actualOldSignedFineProjectedEndpoints432 cutF h step.L step.hL hNM hodd cutC] at hz
  obtain ⟨z0,hz0,rfl⟩:=Finset.mem_image.mp hz
  rw [actualOldSignedNativeDistEq432]
  let root:=fineCenter step.L step.hL hNM b.1
  have hRoot:(T.bond h b).rootL=root:=rfl
  have hPar:par root=toNativeSite b.1:=by
    have h:=congrArg toNativeSite (fineCenterParent step.L step.hL hNM b.1)
    simpa [root,physicalParent,toNativeSite,fromNativeSiteCoord] using h
  rw [←hPar]
  apply actualOldReferenceFineEndpointProjectionRadius432 step hNM root _ bound _ z0 hz0
  intro e he
  have hb:=actualOldNoisePotentialReferenceRadius432 T hLift h b e he
  rw [hRoot] at hb
  have hEnd:=storedStepDist e.1 e.2
  exact ⟨hb.trans (by omega),
    (nativeSupTriangle (toNativeSite root) (toNativeSite e.1) _).trans (Nat.add_le_add hb hEnd)⟩

theorem actualOldQbarCompleteProjectedRadius432(b:Link M.val)(z:NativeSite M.val)
    (hz:z∈(actualOldPhysicalLinkEndpoints432 (T.physicalDQReads idH b)).image par):
    nativeSupDist (toNativeSite b.1) z≤bound/step.L+1:=by
  have hh:=actualOldSignedDQCompleteProjectedRadius432 T cutC hodd hLift idH b z hz
  simpa [actualOldNativeSignedCoord432,actualFirstIdentityChannel432] using hh

end
end Step17Source.Occupied.Marked
