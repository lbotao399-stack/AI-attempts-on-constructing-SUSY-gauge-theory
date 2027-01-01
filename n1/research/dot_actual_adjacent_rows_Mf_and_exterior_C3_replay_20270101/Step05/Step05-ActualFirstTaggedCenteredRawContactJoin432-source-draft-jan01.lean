import Step05ActualTaggedRawCenterProvenance432
import Step05ActualTargetPairContactPhysicalSite432
import ActualChronologicalProjectedSupport432

/-! Every live exact tagged whole raw centering contact joins its
two actual physical origin vertices in the original projected graph.
Retain their full original structural support even after deletion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.NativePair
open Step17Source.Occupied.Reindex
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}{I A:Type*}
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (slot:I→Paper.Component N)(origin:I→A)
variable (D:A→ActualOutputDecoratedRead N M)

def actualFirstTaggedCenteredRaw432 (l:List I):List (ActualTaggedRawCenteredTerm432 I):=
  actualTaggedRawWholeCenter432
    (fun i=>basisVec (targetPairIndex N (slot i)))
    (contactB (nativePlus N.val)) l

theorem actualFirstTaggedCenteredRawContactJoin432
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualFirstTaggedCenteredRaw432 slot l)(hn:t.scalar≠0)
    (p:I×I)(hp:p∈t.contacts)
    (hsite:∀i∈l,Paper.fineSite (slot i).1∈decoratedSupport N (D (origin i)).fine):
    (actualProjectedDecoratedComponents N M L cutN D).Reachable (origin p.1) (origin p.2):=by
  have hloc:∀i j,contactB (nativePlus N.val)
    (basisVec (targetPairIndex N (slot i))) (basisVec (targetPairIndex N (slot j)))≠0→
      (slot i).1=(slot j).1:=fun i j h=>actualTargetPairContact_nonzero_site432 N _ _ h
  have hs:=actualTaggedRawWholeCenterContactLocal432
    (fun i=>basisVec (targetPairIndex N (slot i))) (contactB (nativePlus N.val))
    (fun i=>(slot i).1) hloc l t ht hn p hp
  have hnodes:=actualTaggedRawWholeCenterNodes432
    (fun i=>basisVec (targetPairIndex N (slot i))) (contactB (nativePlus N.val)) l t ht
  have hp1:p.1∈l:=hnodes.mem_iff.mp (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
  have hp2:p.2∈l:=hnodes.mem_iff.mp (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
  apply actualProjectedSameCell_join N M L cutN D (origin p.1) (origin p.2)
    (Paper.fineSite (slot p.1).1) (Paper.fineSite (slot p.2).1) (hsite p.1 hp1) (hsite p.2 hp2)
  rw [hs]

theorem actualFirstTaggedCenteredRawOriginPartition432
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualFirstTaggedCenteredRaw432 slot l):
    (t.survivors++actualTaggedRawContactNodes432 t.contacts).Perm l:=
  actualTaggedRawWholeCenterNodes432 (fun i=>basisVec (targetPairIndex N (slot i)))
    (contactB (nativePlus N.val)) l t ht

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTaggedCenteredRawContactJoin432
