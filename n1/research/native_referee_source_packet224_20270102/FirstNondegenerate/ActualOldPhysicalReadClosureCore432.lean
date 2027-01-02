import ActualOldPhysicalReadTokenCore432
import OriginalActualReplicaParent851
import ActualOldNativeFineCenterCore432
namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
structure CellComplex where
  owns:Link n→Cell
  closure:Cell→Finset (Link n)
  ownedMem:∀ e,e∈closure (owns e)
  lowerClosure:∀ c e,e∈closure c→closure (owns e)⊆closure c
  faceCell:Site n→Fin 4→Fin 4→Cell
  faceWhole:∀x j i,j≠i→ (x,j)∈closure (faceCell x j i) ∧
    (advance x j,i)∈closure (faceCell x j i) ∧
    (advance x i,j)∈closure (faceCell x j i) ∧
    (x,i)∈closure (faceCell x j i)
end
end XuGap.ActualRepairReferenceCell851
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
structure ActualAuxiliaryForestPaths (n:ℕ) [NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []
  bound:ℕ
  length_bound:∀x,(route x).length≤bound
def actualOldColumnRawReads432(F:ActualAuxiliaryForestPaths n)(e:Link n):Finset (Link n):=
  insert e ((actualRouteReads (F.root e.1) (F.route e.1)).toFinset ∪
    (actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))).toFinset)
def actualOldColumnCoarseReads432 {Cell:Type}(L:ℕ)
    (C:CellComplex (n:=m) (Cell:=Cell))(e:Link n):Finset (Link m):=
  if crosses L e.1 e.2 then C.closure (C.owns (physicalParent L e.1,e.2)) else ∅
def actualOldCompleteRawReadUnion432 {FineCell:Type}
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n) (Cell:=FineCell))
    (Sraw SX SV:Finset (Link n)):Finset (Link n):=
  Sraw ∪ (SX.biUnion (actualOldColumnRawReads432 F)) ∪
    (SV.biUnion (fun e=>CF.closure (CF.owns e)))
namespace ActualOldPhysicalRead432
def fullRawSet {FineCell:Type}(r:List (ActualOldPhysicalRead432 n m))
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(guardRaw:Finset (Link n)):Finset (Link n):=
  actualOldCompleteRawReadUnion432 F CF (rawSet r∪guardRaw) (columnSet r) (incomingSet r)
def fullCoarseSet {CoarseCell:Type}(r:List (ActualOldPhysicalRead432 n m))
    (L:ℕ)(CC:CellComplex (n:=m) (Cell:=CoarseCell))(guardCoarse:Finset (Link m)):
    Finset (Link m):=
  guardCoarse∪((coarseSet r).biUnion (fun e=>CC.closure (CC.owns e)))∪
    ((columnSet r).biUnion (actualOldColumnCoarseReads432 L CC))
end ActualOldPhysicalRead432
end
end Step17Source.Occupied.Marked
#print axioms XuGap.ActualRepairReferenceCell851.CellComplex
#print axioms Step17Source.Occupied.Marked.ActualAuxiliaryForestPaths
#print axioms Step17Source.Occupied.Marked.actualOldColumnRawReads432
#print axioms Step17Source.Occupied.Marked.actualOldColumnCoarseReads432
#print axioms Step17Source.Occupied.Marked.ActualOldPhysicalRead432.fullRawSet
#print axioms Step17Source.Occupied.Marked.ActualOldPhysicalRead432.fullCoarseSet
