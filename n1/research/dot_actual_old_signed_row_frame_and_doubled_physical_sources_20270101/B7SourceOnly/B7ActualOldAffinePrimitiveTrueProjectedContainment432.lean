import B7ActualOldOffsetActualPhysicalProjectedRadius432
import B7ActualOldAffineFProjectedRadiusFromOffsetFrozen432

/-! Direct full physical primitive actual selected column
read radius. No free hPrimitive/hL/hF/hOffset geometry:
actual bounded-cut EAll/M/Carry and copied Qbar, same
physical row potential and complete frozen contribution.
Only original root-table lift and selector scale receipts.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeOwnerFineCount851 XuGap.ActualRepairMarkComponents851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualSixPhysicalRows851
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(hodd:2*((step.L-1)/2)=step.L-1)
variable (R:ℕ)(tc rsel:ℝ)
local notation "par"=>nativeCenteredParent (m:=M.val) step.L
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "pot" u=>actualOldAffinePotentialPhysical432 T R u
local notation "off" u=>actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel u
local notation "sA" u=>actualOldNativeSignedCoord432 u.1 (actualOldInputReferenceAnchor432 step u.2)
local notation "proj"=>actualOldAffineProjectedPacket432 T
local notation "Qcap"=>(16*P+2*step.L+1)/step.L+1
local notation "Dpot"=>max ((R+5)/step.L+1) Qcap
local notation "B"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "D0"=>((B+1)/2)/step.L+1
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldAffinePotentialSignedAnchorRadius432(u:Row)(q:Col)(hq:q.1∈pot u):
    nativeSupDist (sA u) (par q.1.1)≤Dpot:=by
  rcases u with ⟨h,u⟩
  cases u with
  | inr b=>
    have hz:par q.1.1∈(actualOldPhysicalLinkEndpoints432
      (T.physicalDQReads h b.1)).image par:=
      Finset.mem_image.mpr ⟨q.1.1,(actualOldPhysicalLinkEndpoint_mem432 _ _ hq).1,rfl⟩
    exact (actualOldSignedDQCompleteProjectedRadius432 T cutC hodd hLift h b.1 _ hz).trans (le_max_right _ _)
  | inl p=>
    have hz:par q.1.1∈(actualOldPhysicalLinkEndpoints432
      ((actualOldOrdinaryReferenceFinePotential432 R p.1).image
        (actualOldOrdinarySignedNativeStored432 cutF h))).image par:=
      Finset.mem_image.mpr ⟨q.1.1,(actualOldPhysicalLinkEndpoint_mem432 _ _ hq).1,rfl⟩
    rw [actualOldSignedFineProjectedEndpoints432 cutF h step.L step.hL hNM hodd cutC] at hz
    obtain ⟨z0,hz0,heq⟩:=Finset.mem_image.mp hz
    rw [←heq]
    change nativeSupDist (actualOldNativeSignedCoord432 h (par p.1.1))
      (actualOldNativeSignedCoord432 h z0)≤Dpot
    rw [actualOldSignedNativeDistEq432]
    apply le_trans (actualOldReferenceFineEndpointProjectionRadius432 step hNM p.1.1 _ (R+5) _ z0 hz0)
      (le_max_left _ _)
    intro e he
    have h0:=actualOldFinePotentialReferenceBaseRadius432 R p.1 e he
    have h1:=storedStepDist e.1 e.2
    exact ⟨h0.trans (by omega),
      (nativeSupTriangle (toNativeSite p.1.1) (toNativeSite e.1) _).trans (Nat.add_le_add h0 h1)⟩

def actualOldAffinePrimitiveTrueProjectedRadius432(bsel:ℕ):ℕ:=
  let Doff:=Dpot+max ((R+2)/step.L+1) (R/step.L+1+(max (R/step.L) bsel+2))+Qcap
  let Dl:=D0+2
  let Df:=max Doff (D0+max Dl 2)
  max Df (D0+Dl)

variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
theorem actualOldAffinePrimitiveTrueProjectedContainment432(bsel:ℕ)
    (ht:0<tc)(hrsel:0<rsel)(hbsel:rsel*Real.log (2/tc)≤(bsel:ℝ))
    (q:Col)(z:NativeSite M.val)
    (hz:z∈proj (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel q)):
    nativeSupDist (par q.1.1) z≤actualOldAffinePrimitiveTrueProjectedRadius432 (step:=step) R bsel:=by
  let Doff:=Dpot+max ((R+2)/step.L+1) (R/step.L+1+(max (R/step.L) bsel+2))+Qcap
  let Dl:=D0+2
  have hL:∀u:Row,∀k:Col,k.1∈pot u→∀z∈proj (actualOldAffineLRead432 T R u k),
      nativeSupDist (par k.1.1) z≤Dl:=
    actualOldAffineLReadProjectedRadius432 T R hLift
  have hOff:∀u:Row,∀k:Col,k.1∈pot u→∀z∈proj (off u),
      nativeSupDist (par k.1.1) z≤Doff:=by
    intro u k hk z hz
    have h1:=actualOldAffinePotentialSignedAnchorRadius432 T cutC hodd R hLift u k hk
    rw [nativeSupSymm] at h1
    have h2:=actualOldOffsetPhysicalAnchorRadius432 T cutC hodd R tc rsel hLift bsel ht hrsel hbsel u z hz
    have hh:=(nativeSupTriangle (par k.1.1) (sA u) z).trans (Nat.add_le_add h1 h2)
    exact hh.trans_eq (by dsimp [Doff];omega)
  have hF:=actualOldAffineFProjectedRadiusFromOffsetFrozen432 T cutC R sites r tree tc rsel hLift Doff Dl hOff hL
  apply actualOldAffineProjectedPrimitiveRadiusFromRows432 T cutC R sites r tree tc rsel hLift
    (max Doff (D0+max Dl 2)) Dl _ _ q z hz
  · intro u k hk z hz
    exact hF u k ((Finset.mem_filter.mp (Finset.mem_product.mp hk).1).1) z hz
  · intro u k hk z hz
    exact hL u k ((Finset.mem_filter.mp (Finset.mem_product.mp hk).1).1) z hz

end
end Step17Source.Occupied.Marked
