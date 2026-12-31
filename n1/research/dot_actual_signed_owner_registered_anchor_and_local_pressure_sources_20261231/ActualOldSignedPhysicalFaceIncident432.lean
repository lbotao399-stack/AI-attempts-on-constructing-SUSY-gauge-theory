import ActualOldSignedPhysicalFaceEquiv432
import ActualOldAllChannelCopiedAffineRows432
import OriginalActualTypedSeedGeometry851
import OriginalActualInnerUnionReserve851

/-! Actual old signed ordinary identity channel and true physical
flagged-face incident owner. A channel's oriented initial anchor
is one incident physical vertex, while its sorted lower face is
the true chord key. No substitution of lower corner for energy
anchors on unflagged faces. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualTypedSeedBall851 XuGap.ActualNativeH2OwnerJoin851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local notation "H" => ActualFirstSignedChannel432

theorem actualOldSignedNativeOrientedStartIdentity432 (cut:Paper.Lattice N)(x:Site N.val):
    actualOldSignedNativeOrientedStart432 cut actualFirstIdentityChannel432 x=x:=by
  simp [actualOldSignedNativeOrientedStart432,actualFirstSignedMidSiteAt432,
    actualFirstSignedSite432,actualFirstIdentityChannel432]

theorem actualOldOrdinarySignedNativeFieldIdentity432 (cut:Paper.Lattice N)(U:Config N.val):
    actualOldOrdinarySignedNativeField432 N cut U actualFirstIdentityChannel432=U:=by
  unfold actualOldOrdinarySignedNativeField432
  have he:actualFirstSignedMidPullFieldAt432 N actualFirstIdentityChannel432 (cut+1)
      (actualNativeFieldToPaper N cut U)=actualNativeFieldToPaper N cut U:=by
    funext e
    rcases e with ⟨x,i⟩
    simp [actualFirstSignedMidPullFieldAt432,actualFirstSignedMidStoredAt432,
      actualFirstSignedMidSiteAt432,actualFirstSignedSite432,actualFirstIdentityChannel432]
  rw [he]
  exact actualNativeFieldToPaper_reindex N cut U

theorem actualOldNativePositiveStep432 (cut:Paper.Lattice N)(x:Site N.val)(i:Fin 4):
    (siteEquiv N cut).symm (siteEquiv N cut x+Paper.unitStep i)=advance x i:=by
  apply (siteEquiv N cut).injective
  rw [Equiv.apply_symm_apply,advance_equal]

/-- Exact original physical positive face incident roster on the
registered sorted face. The oriented initial site may be any one
of these four, never an unrelated chart base. -/
def actualOldPhysicalRegisteredFaceIncident432 (f:RegisteredFace N.val):Finset (Site N.val):=
  {f.1,advance f.1 (orderedFaceAxis f.2 0),advance f.1 (orderedFaceAxis f.2 1),
    advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)}

theorem actualOldSignedNativeFaceIncident432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):
    actualOldSignedNativeOrientedStart432 cut h f.1∈
      actualOldPhysicalRegisteredFaceIncident432 (actualOldSignedNativeFace432 cut h f):=by
  classical
  let F:=actualOldSignedNativeFace432 cut h f
  have Hx:=actualOldSignedPhysicalStartIncident432 cut h (siteEquiv N cut f.1)
    (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  have hbase:=actualOldSignedNativeFaceLowerRead432 cut h f
  let x:=actualOldSignedNativeOrientedStart432 cut h f.1
  have hx:siteEquiv N cut x=actualFirstSignedMidSiteAt432 N h (cut+1) (siteEquiv N cut f.1):=by
    simp [x,actualOldSignedNativeOrientedStart432]
  have hstep (i:Fin 4):siteEquiv N cut (advance F.1 i)=siteEquiv N cut F.1+Paper.unitStep i:=by
    rw [advance_equal]
  have htwo (i j:Fin 4):siteEquiv N cut (advance (advance F.1 i) j)=
      siteEquiv N cut F.1+Paper.unitStep i+Paper.unitStep j:=by
    rw [advance_equal,hstep]
  change x∈actualOldPhysicalRegisteredFaceIncident432 F
  simp only [actualOldPhysicalRegisteredFaceIncident432,Finset.mem_insert,Finset.mem_singleton]
  rcases actualOldSignedPlaneOrder432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
  · rcases Hx with hh|hh|hh|hh
    · left
      exact (siteEquiv N cut).injective (hx.trans (hh.trans hbase.symm))
    · right; left
      apply (siteEquiv N cut).injective
      rw [hx,hstep,show orderedFaceAxis F.2 0=h.1 (orderedFaceAxis f.2 0) from h0,hbase]
      exact hh
    · right; right; left
      apply (siteEquiv N cut).injective
      rw [hx,hstep,show orderedFaceAxis F.2 1=h.1 (orderedFaceAxis f.2 1) from h1,hbase]
      exact hh
    · right; right; right
      apply (siteEquiv N cut).injective
      rw [hx,htwo,show orderedFaceAxis F.2 0=h.1 (orderedFaceAxis f.2 0) from h0,
        show orderedFaceAxis F.2 1=h.1 (orderedFaceAxis f.2 1) from h1,hbase]
      exact hh
  · rcases Hx with hh|hh|hh|hh
    · left
      exact (siteEquiv N cut).injective (hx.trans (hh.trans hbase.symm))
    · right; right; left
      apply (siteEquiv N cut).injective
      rw [hx,hstep,show orderedFaceAxis F.2 1=h.1 (orderedFaceAxis f.2 0) from h1,hbase]
      exact hh
    · right; left
      apply (siteEquiv N cut).injective
      rw [hx,hstep,show orderedFaceAxis F.2 0=h.1 (orderedFaceAxis f.2 1) from h0,hbase]
      exact hh
    · right; right; right
      apply (siteEquiv N cut).injective
      rw [hx,htwo,show orderedFaceAxis F.2 0=h.1 (orderedFaceAxis f.2 1) from h0,
        show orderedFaceAxis F.2 1=h.1 (orderedFaceAxis f.2 0) from h1,hbase]
      exact hh.trans (by abel)

/-- Both actual incident vertices are within two native steps on
the original coarse torus. This does not move the energy anchor. -/
theorem actualOldPhysicalFaceIncidentDistance432 (f:RegisteredFace N.val)(y:Site N.val)
    (hy:y∈actualOldPhysicalRegisteredFaceIncident432 f):
    dist (toNativeSite f.1) (toNativeSite y)≤2:=by
  classical
  simp only [actualOldPhysicalRegisteredFaceIncident432,Finset.mem_insert,Finset.mem_singleton] at hy
  have hstep (x:Site N.val)(i:Fin 4):dist (toNativeSite x) (toNativeSite (advance x i))≤1:=by
    exact_mod_cast coarseAdvanceNear x i
  rcases hy with rfl|rfl|rfl|rfl
  · simp
  · exact (hstep _ _).trans (by norm_num)
  · exact (hstep _ _).trans (by norm_num)
  · exact (dist_triangle _ (toNativeSite (advance f.1 (orderedFaceAxis f.2 0))) _).trans
      (add_le_add (hstep _ _) (hstep _ _))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedNativeFaceIncident432
