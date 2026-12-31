import ActualFirstHeldSameXDistinctP1432
import Step05ActualOriginalAxialPass432

/-! Corrected literal hard2 no-seed pair: UfineStar is physical N*2;
Vs=fermionLinks(UfineStar) MID N, Vraw=A.rawMID, X=repairedFine
on Vraw MID N; raw physical marks remain A.rawFine. Source-only.
Two hard-half pass receipts and actual MID discrepancy plateau
are explicit. No global P0/P1 equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairRectCuts432
  XuGap.ActualRepairPathCompatibility851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Same original actual framed repair, then literal undo. Passing
raw equality proved in framed field yields exact original link. -/
theorem actualOccupiedReferenceRawOfFramed432 {n:ℕ}[NeZero n] {Cell:Type}
    (U:Config n)(gf:Site n→SU2)(C:CellComplex (n:=n)(Cell:=Cell))
    (a:ℝ)(fit:Cell→Site n→SU2)(e:Link n)
    (h:repairedReference C (gaugeFrame gf U) a fit e=gaugeFrame gf U e):
    actualOccupiedReferenceField U gf C a fit e=U e:=by
  unfold actualOccupiedReferenceField gaugeFrame
  change (gf e.1)⁻¹*repairedReference C (gaugeFrame gf U) a fit e*
    ((gf (advance e.1 e.2))⁻¹)⁻¹=U e
  rw [h]
  unfold gaugeFrame
  group

namespace ActualFirstHeldPhysicalCoordinates
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
variable (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)

def actualFirstRawPhysicalFineRef432(z:A.used→ℝ):Config (N*2).val:=
  actualOccupiedReferenceField (A.rawNative z) gf CF aF (fitF z)

def actualFirstRawMidPaperSite432(l:Link N.val):Paper.Lattice N:=
  siteEquiv N cutF l.1

def actualFirstRawMidFirstHalf432(l:Link N.val):Link (N*2).val:=
  ((siteEquiv (N*2) A.cut).symm (Paper.fineSite (actualFirstRawMidPaperSite432 cutF l)),l.2)

def actualFirstRawMidSecondHalf432(l:Link N.val):Link (N*2).val:=
  ((siteEquiv (N*2) A.cut).symm
      (Paper.fineSite (actualFirstRawMidPaperSite432 cutF l)+Paper.unitStep l.2),l.2)

/-- Vstar equality on the actual MID read from both genuine
hard-fine repaired-reference half links. The actual native→Paper
and Paper fermionLinks conversion are both literal. -/
theorem actualFirstMidVstarRawOfBothHalves432(z:A.used→ℝ)(l:Link N.val)
    (h1:actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidFirstHalf432 A cutF l)=
      A.rawNative z (actualFirstRawMidFirstHalf432 A cutF l))
    (h2:actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidSecondHalf432 A cutF l)=
      A.rawNative z (actualFirstRawMidSecondHalf432 A cutF l)):
    (A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z).Vstar l=
      A.rawMID cutF z l:=by
  unfold ActualFirstHeldPhysicalCoordinates.repairedSameX
  unfold ActualFirstHeldPhysicalCoordinates.rawMID ActualFirstHeldPhysicalCoordinates.rawFine
  unfold sourceConfig Paper.fermionLinks actualNativeFieldToPaper
  change sourceLink
      (HeldHaar.ownerLink (actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidFirstHalf432 A cutF l)) *
       HeldHaar.ownerLink (actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidSecondHalf432 A cutF l)))=
    sourceLink
      (HeldHaar.ownerLink (A.rawNative z (actualFirstRawMidFirstHalf432 A cutF l)) *
       HeldHaar.ownerLink (A.rawNative z (actualFirstRawMidSecondHalf432 A cutF l)))
  rw [h1,h2]

/-- Corrected X on the actual MID level: both Vf and Vcolumn equal
Vraw whenever literal original MID clip plateau holds against Us.
If original coarse crossing is raw-passing, same replica equality
transports actual hclose from original coarse U to Us. -/
theorem actualFirstMidSameXRawOfPlateau432(z:A.used→ℝ)(l:Link N.val)
    (hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (hReplica:(centeredReplica L (actualOccupiedReferenceField U gc CC aC fitC):Config N.val) l=
      (centeredReplica L U:Config N.val) l)
    (hclose:chord
      (gaugeFrame (fun x=>(actualAuxiliaryUndoFrame (A.rawMID cutF z) forest x)⁻¹)
        (A.rawMID cutF z) l*((centeredReplica L U:Config N.val) l)⁻¹)≤d0):
    (A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z).Vf l=
      A.rawMID cutF z l∧
    (A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z).Vcolumn l=
      A.rawMID cutF z l:=by
  have h:=repairedFineUnchanged L (actualOccupiedReferenceField U gc CC aC fitC)
    (A.rawMID cutF z) (actualAuxiliaryUndoFrame (A.rawMID cutF z) forest)
    d0 hd hd1 χ hχ l (by rw [hReplica];exact hclose)
  exact ⟨h,h⟩

/-- True local no-seed MID pair equality, not global identification.
The explicit true fine-half raw pass receipts are supplied by actual
original deterministic axial guard theorem on both links; replica
agreement only for tested crossing, actual plateau from original §3
with true MID curvature and coarse discrepancy. -/
theorem actualFirstLocalNoSeedMidPair432(z:A.used→ℝ)(l:Link N.val)
    (hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (h1:actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidFirstHalf432 A cutF l)=
      A.rawNative z (actualFirstRawMidFirstHalf432 A cutF l))
    (h2:actualFirstRawPhysicalFineRef432 A gf CF fitF aF z
        (actualFirstRawMidSecondHalf432 A cutF l)=
      A.rawNative z (actualFirstRawMidSecondHalf432 A cutF l))
    (hReplica:(centeredReplica L (actualOccupiedReferenceField U gc CC aC fitC):Config N.val) l=
      (centeredReplica L U:Config N.val) l)
    (hclose:chord
      (gaugeFrame (fun x=>(actualAuxiliaryUndoFrame (A.rawMID cutF z) forest x)⁻¹)
        (A.rawMID cutF z) l*((centeredReplica L U:Config N.val) l)⁻¹)≤d0):
    let pair:=A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
    pair.Vstar l=A.rawMID cutF z l∧pair.Vf l=A.rawMID cutF z l∧
      pair.Vcolumn l=A.rawMID cutF z l:=by
  exact ⟨actualFirstMidVstarRawOfBothHalves432 A L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z l h1 h2,
    actualFirstMidSameXRawOfPlateau432 A L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z l hd hd1 hχ hReplica hclose⟩

end ActualFirstHeldPhysicalCoordinates
section ActualPeriodicRaw
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (r:ℕ):DecidableEq (RecordDisplacement r):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {H:ℕ}(r:ℕ)
variable (ξ:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (cubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r ξ cubes

/-- Actual raw small-plaquette guard implies original framed and
undone raw link, with true original midpoint owner. Gauge frame
conjugation does not change plaquette chord. -/
theorem actualOccupiedReferenceAxialRawLocal432
    (G:ActualPeriodicStratificationReceipt432 r ξ cubes)
    (hlarge:8*H<n)(V:Config n)(gf:Site n→SU2)(a0 τ:ℝ)
    (hτ:0≤τ)(hPrice:12*(H:ℝ)*τ≤a0)
    (fit:Cell→Site n→SU2)(e:Link n)
    (hSmall:∀x:Site n,∀j i,j≠i→nativeSupDist (toNativeSite e.1) (toNativeSite x)≤4*H→
      chord (plaquetteGroup V x j i)≤τ):
    actualOccupiedReferenceField V gf (actualPeriodicCellComplex432 r ξ cubes G) a0 fit e=V e:=by
  apply actualOccupiedReferenceRawOfFramed432
  apply actualOriginalAxialRawLocal432 r ξ cubes G hlarge (gaugeFrame gf V) e τ a0 hτ hPrice
  intro x j i hne hD
  rw [gaugeFramePlaquetteChord]
  exact hSmall x j i hne hD

end ActualPeriodicRaw

section ActualFirstTrueGuard
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (r:ℕ):DecidableEq (RecordDisplacement r):=Classical.decEq _
local instance : NeZero (384*(N*2).val):=⟨by have hh:0<(N*2).val:=by positivity;omega⟩
local instance : NeZero (384*M.val):=⟨by have hh:0<M.val:=by positivity;omega⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable {HF HC:ℕ}(rF rC:ℕ)
variable (ξF:DisplacementFields (n:=(N*2).val) (384*rF)×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (ξC:DisplacementFields (n:=M.val) (384*rC)×ScaledMarks M.val PhysicalSignedTagGroup)
variable (cubesF:Finset (PeriodicRect432 (N*2).val HF))(cubesC:Finset (PeriodicRect432 M.val HC))
variable (GF:ActualPeriodicStratificationReceipt432 rF ξF cubesF)
  (GC:ActualPeriodicStratificationReceipt432 rC ξC cubesC)
local notation "CF" => actualPeriodicCellComplex432 rF ξF cubesF GF
local notation "CC" => actualPeriodicCellComplex432 rC ξC cubesC GC

/-- Exact actual local no-seed corrected first MID pair from true
hard-fine and coarse plaquette guard windows, plus original MID
hclose. Coarse replica raw pass is needed only on the actual
crossing: internal link is identically 1. Both actual physical
fine halves tested. No independent h1/h2 or hReplica. The reference
fit lists may be the actual generated ξ schedules; the passing rule
does not read their failed-fit frame on this passing branch. -/
theorem actualFirstNoSeedMidPairFromTrueGuards432
    (hLargeF:8*HF<(N*2).val)(hLargeC:8*HC<M.val)
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (fitF:(A.used→ℝ)→ActualPeriodicCell432 rF ξF cubesF→Site (N*2).val→SU2)
    (fitC:ActualPeriodicCell432 rC ξC cubesC→Site M.val→SU2)
    (aF aC d0 τF τC:ℝ)(hτF:0≤τF)(hτC:0≤τC)
    (hPriceF:12*(HF:ℝ)*τF≤aF)(hPriceC:12*(HC:ℝ)*τC≤aC)
    (χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ)(l:Link N.val)(hd:0<d0)(hd1:d0<1)(hχ:∀s,s≤1→χ s=1)
    (hFineSmall:∀e:Link (N*2).val,
      (e=ActualFirstHeldPhysicalCoordinates.actualFirstRawMidFirstHalf432 A cutF l∨
       e=ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432 A cutF l)→
      ∀x:Site (N*2).val,∀j i,j≠i→nativeSupDist (toNativeSite e.1) (toNativeSite x)≤4*HF→
      chord (plaquetteGroup (A.rawNative z) x j i)≤τF)
    (hCoarseSmall:crosses L l.1 l.2→
      ∀x:Site M.val,∀j i,j≠i→
        nativeSupDist (toNativeSite (physicalParent L l.1)) (toNativeSite x)≤4*HC→
      chord (plaquetteGroup U x j i)≤τC)
    (hclose:chord (gaugeFrame (fun x=>(actualAuxiliaryUndoFrame (A.rawMID cutF z) forest x)⁻¹)
        (A.rawMID cutF z) l*((centeredReplica L U:Config N.val) l)⁻¹)≤d0):
    let pair:=A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
    pair.Vstar l=A.rawMID cutF z l∧pair.Vf l=A.rawMID cutF z l∧
      pair.Vcolumn l=A.rawMID cutF z l:=by
  let e1:=ActualFirstHeldPhysicalCoordinates.actualFirstRawMidFirstHalf432 A cutF l
  let e2:=ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432 A cutF l
  have hFine:∀e:Link (N*2).val,e=e1∨e=e2→
      ActualFirstHeldPhysicalCoordinates.actualFirstRawPhysicalFineRef432 A gf CF fitF aF z e=
        A.rawNative z e:=by
    intro e he
    exact actualOccupiedReferenceAxialRawLocal432 rF ξF cubesF GF hLargeF
      (A.rawNative z) gf aF τF hτF hPriceF (fitF z) e (hFineSmall e he)
  have hReplica:(centeredReplica L (actualOccupiedReferenceField U gc CC aC fitC):Config N.val) l=
      (centeredReplica L U:Config N.val) l:=by
    unfold centeredReplica
    split
    · rename_i hc
      exact actualOccupiedReferenceAxialRawLocal432 rC ξC cubesC GC hLargeC
        U gc aC τC hτC hPriceC fitC (physicalParent L l.1,l.2) (hCoarseSmall hc)
    · rfl
  exact ActualFirstHeldPhysicalCoordinates.actualFirstLocalNoSeedMidPair432 A L cutF U gf gc CF CC
    fitF fitC aF aC d0 χ forest z l hd hd1 hχ (hFine e1 (Or.inl rfl))
      (hFine e2 (Or.inr rfl)) hReplica hclose

end ActualFirstTrueGuard

end Step17Source.Occupied.Marked
