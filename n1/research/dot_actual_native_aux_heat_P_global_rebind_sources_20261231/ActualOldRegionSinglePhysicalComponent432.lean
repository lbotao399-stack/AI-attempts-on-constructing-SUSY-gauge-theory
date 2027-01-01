import ActualOldPaddedChangedRegion432
import ActualOldOrdinaryProjectedGraphAdapter432

/-! Each actual ordinary changed region belongs to one of
the genuine projected selected components. The physical
seed assignment must be the actual earlier typed failed-test
key, with its original padded support. No new seed copy for a
region, no independent Hilbert/graph field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{V C:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:Finset (ActualMidStoredLink432 N))(shared:A→A→Prop)
variable (D:V→ActualOrdinaryDecoratedRead N.val M.val)(L:ℕ)
variable (p:V→C)
variable (seed:A→V)

/-- The true projected gas components already join any
actual common output read. If each padded-link adjacency
has such an actual shared read (incident plaquette padding
or same known physical seed), all links in the changed
region are in one component. -/
theorem actualOldRegionSameComponent432
    (hp:∀i j,p i=p j↔(actualOrdinaryProjectedComponents D L).Reachable i j)
    (hEdge:∀e f,actualOldChangedRegionEdge432 A shared e f→
      ∃x:NativeSite M.val,x∈ordinaryOutputCompleteSupport L (D (seed e)) ∧
        x∈ordinaryOutputCompleteSupport L (D (seed f)))
    (e f:A)
    (h:Relation.EqvGen (actualOldChangedRegionEdge432 A shared) e f):
    p (seed e)=p (seed f):=by
  induction h with
  | rel x y hxy=>
    obtain ⟨r,hr1,hr2⟩:=hEdge x y hxy
    exact (hp _ _).mpr (actualOrdinarySharedOutputRead_join D L _ _ r hr1 hr2)
  | refl x=>rfl
  | symm x y _ ih=>exact ih.symm
  | trans x y z _ _ hxy hyz=>exact hxy.trans hyz

/-- Quotient-lift of the actual region into its unique genuine
projected component. The whole local Duhamel region word is
attached to this component's original seed support once. -/
def actualOldRegionPhysicalComponent432
    (hp:∀i j,p i=p j↔(actualOrdinaryProjectedComponents D L).Reachable i j)
    (hEdge:∀e f,actualOldChangedRegionEdge432 A shared e f→
      ∃x:NativeSite M.val,x∈ordinaryOutputCompleteSupport L (D (seed e)) ∧
        x∈ordinaryOutputCompleteSupport L (D (seed f))):
    ActualOldChangedRegionQuotient432 A shared→C:=
  Quotient.lift (fun e:A=>p (seed e))
    (actualOldRegionSameComponent432 A shared D L p seed hp hEdge)

theorem actualOldRegionPhysicalComponent_mk432
    (hp:∀i j,p i=p j↔(actualOrdinaryProjectedComponents D L).Reachable i j)
    (hEdge:∀e f,actualOldChangedRegionEdge432 A shared e f→
      ∃x:NativeSite M.val,x∈ordinaryOutputCompleteSupport L (D (seed e)) ∧
        x∈ordinaryOutputCompleteSupport L (D (seed f)))
    (e:A):
    actualOldRegionPhysicalComponent432 A shared D L p seed hp hEdge (Quotient.mk _ e)=
      p (seed e):=rfl

end
end Step17Source.Occupied.Marked
