import B7ActualOldAffineProjectedPrimitiveRadiusFromRows432
import B7ActualOldAffineColumnCompleteMaskDecisionRoster432

/-! Exact FRead radius from its real copied offset and all
actual frozen L rows. No new free FRead geometry and no
evaluated nonzero selection. This consumes actual per-row
offset and per-column L geometry (the primitive path sources),
including the full identity-channel Qbar projection.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeOwnerFineCount851 XuGap.ActualRepairMarkComponents851
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)(sites:Seed→Finset (NativeSite M.val))
  (r:ℝ)(tree:Link N.val→Bool)(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "a" e=>nativeCenteredParent (m:=M.val) step.L e.1
local notation "pot" u=>actualOldAffinePotentialPhysical432 T R u
local notation "Q"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "D0"=>((Q+1)/2)/step.L+1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldAffineFProjectedRadiusFromOffsetFrozen432(Doff Dl:ℕ)
    (hOff:∀u:Row,∀q:Col,q.1∈pot u→∀x∈actualOldAffineProjectedPacket432 T
      (actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel u),
      nativeSupDist (a q.1) x≤Doff)
    (hL:∀u:Row,∀k:Col,k.1∈pot u→∀x∈actualOldAffineProjectedPacket432 T
      (actualOldAffineLRead432 T R u k),nativeSupDist (a k.1) x≤Dl)
    (u:Row)(q:Col)(hq:q.1∈pot u)(x:NativeSite M.val)
    (hx:x∈actualOldAffineProjectedPacket432 T
      (actualOldAffineFRead432 T cutC R sites r tree tc rsel u)):
    nativeSupDist (a q.1) x≤max Doff (D0+max Dl 2):=by
  classical
  unfold actualOldAffineFRead432 at hx
  rw [actualOldAffineProjectedPacketUnion432,actualOldAffineProjectedPacketUnion432,
    actualOldAffineProjectedPacketBiUnion432] at hx
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hx with hx|hx
    · exact (hOff u q hq x hx).trans (le_max_left _ _)
    · obtain ⟨k,hk,hx⟩:=Finset.mem_biUnion.mp hx
      have hp:k.1∈pot u:=(Finset.mem_filter.mp (Finset.mem_product.mp hk).1).1
      have hd:=actualOldMidpointToProjectedParentRadius432 step.L Q step.hL hNM q.1 k.1
        (actualOldAffinePotentialPhysicalDiameter432 T R hLift u q.1 k.1 hq hp)
      exact ((nativeSupTriangle (a q.1) (a k.1) x).trans
        (Nat.add_le_add hd ((hL u k hp x hx).trans (le_max_left _ _)))).trans (le_max_right _ _)
  · have hx':x∈(actualOldPhysicalLinkEndpoints432
      (actualOldAffineFrozenPotential432 T R sites r tree u)).image
      (nativeCenteredParent (m:=M.val) step.L):=by
      simpa [actualOldAffineProjectedPacket432,actualOldAffineQbarCopiedReads432] using hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx'
    unfold actualOldPhysicalLinkEndpoints432 at hy
    obtain ⟨e,he,hy⟩:=Finset.mem_biUnion.mp hy
    have hp:e∈pot u:=(Finset.mem_filter.mp he).1
    have hd:=actualOldMidpointToProjectedParentRadius432 step.L Q step.hL hNM q.1 e
      (actualOldAffinePotentialPhysicalDiameter432 T R hLift u q.1 e hq hp)
    have hEnd:nativeSupDist (a e) (nativeCenteredParent (m:=M.val) step.L y)≤2:=by
      rcases Finset.mem_insert.mp hy with h|h
      · subst y;simp [nativeSupSelf]
      · have h':y=advance e.1 e.2:=Finset.mem_singleton.mp h
        subst y
        exact (actualOldCenteredParentDist432 step.L 1 step.hL hNM e.1
          (advance e.1 e.2) (storedStepDist e.1 e.2)).trans (by
            have h:=Nat.div_le_self 1 step.L;omega)
    exact ((nativeSupTriangle (a q.1) (a e) _).trans
      (Nat.add_le_add hd (hEnd.trans (le_max_right _ _)))).trans (le_max_right _ _)
end
end Step17Source.Occupied.Marked
