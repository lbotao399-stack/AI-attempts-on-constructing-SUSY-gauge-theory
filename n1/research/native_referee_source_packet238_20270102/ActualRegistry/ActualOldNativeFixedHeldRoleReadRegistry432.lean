import ActualOldNativeFirstPhysicalFixedObserver432
import ActualThreeListAssignmentReadRegistry432
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualFiniteSU2OverlapU01 OriginalActualThreeListArgumentMatrices948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {Z I J Q R Read:Type}

/-- Actual ordered base reads of the SAME chosen finite held path
subtype, not a post-sum numerical support. -/
def actualOldNativeHeldFixedShapePathReads432
    (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
    (h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (F:∀i j,Finset (A.Path i j))(f:Q≃I×Fin 3)(g:R≃J×Fin 3):
    ActualPathReadRegistry432 (actualOldNativeHeldFixedShapePath432 A B h F f g).shape Read:=
  actualFinitePathReindexReads432 (actualFiniteColorPathReads432 A F) f g

theorem actualOldNativeHeldFixedShapePathReadsAt432
    (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
    (h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (F:∀i j,Finset (A.Path i j))(f:Q≃I×Fin 3)(g:R≃J×Fin 3)
    (z:Z)(i:Q)(j:R)(p:(actualOldNativeHeldFixedShapePath432 A B h F f g).shape.Path i j):
    actualOldNativeHeldFixedShapePathReads432 A B h F f g i j p=
    (B z).reads (f i).1 (g j).1 ((h z).shape (f i).1 (g j).1 p.1):=
  (h z).sameReads (f i).1 (g j).1 p.1

variable {n m:ℕ}[NeZero n][NeZero m]
structure ActualOldNativeResolvedHeldReads432 (bank:ActualOldNativeHeldResolvedWick432 Z n m)(Read:Type) where
  plus:ActualPathReadRegistry432 bank.plus.shape Read
  J:ActualPathReadRegistry432 bank.J.shape Read
  minus:ActualPathReadRegistry432 bank.minus.shape Read
  P:ActualPathReadRegistry432 bank.P.shape Read
  Pc:ActualPathReadRegistry432 bank.Pc.shape Read
  M0:ActualPathReadRegistry432 bank.M0.shape Read
  Mc:ActualPathReadRegistry432 bank.Mc.shape Read
  Ep:ActualPathReadRegistry432 bank.Ep.shape Read
  Eh:ActualPathReadRegistry432 bank.Eh.shape Read

/-- All nine literal actual primitive keeps, their same endpoint slot
split and same assigned read roster; no numerical cancellation can
delete a read even if the coefficient vanishes. -/
def actualOldNativeResolvedHeldFixedReads432
    (W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:∀z,ActualOldNativePrimitiveShape432 W (Wt z))
    (keep:ActualOldNativePrimitiveKeep432 W):
    ActualOldNativeResolvedHeldReads432 (actualOldNativeResolvedHeldFixedWick432 W Wt h keep) Read:=
  let F:=actualOldNativeSpinSlotSplit432 n
  let C:=actualOldNativeSpinSlotSplit432 m
  ⟨actualOldNativeHeldFixedShapePathReads432 W.Pplus (fun z=>(Wt z).Pplus) (fun z=>(h z).plus) keep.plus F F,
   actualOldNativeHeldFixedShapePathReads432 W.J (fun z=>(Wt z).J) (fun z=>(h z).J) keep.J F F,
   actualOldNativeHeldFixedShapePathReads432 W.Pminus (fun z=>(Wt z).Pminus) (fun z=>(h z).minus) keep.minus F F,
   actualOldNativeHeldFixedShapePathReads432 W.P (fun z=>(Wt z).P) (fun z=>(h z).P) keep.P F F,
   actualOldNativeHeldFixedShapePathReads432 W.Pc (fun z=>(Wt z).Pc) (fun z=>(h z).Pc) keep.Pc F F,
   actualOldNativeHeldFixedShapePathReads432 W.M0 (fun z=>(Wt z).M0) (fun z=>(h z).M0) keep.M0 F F,
   actualOldNativeHeldFixedShapePathReads432 W.Mc (fun z=>(Wt z).Mc) (fun z=>(h z).Mc) keep.Mc F F,
   actualOldNativeHeldFixedShapePathReads432 W.Ep (fun z=>(Wt z).Ep) (fun z=>(h z).Ep) keep.Ep C F,
   actualOldNativeHeldFixedShapePathReads432 W.Eh (fun z=>(Wt z).Eh) (fun z=>(h z).Eh) keep.Eh F C⟩

def ActualOldNativeResolvedHeldReads432.openReads
    {P:ActualOldNativeHeldResolvedWick432 Z n m}(R:ActualOldNativeResolvedHeldReads432 P Read):
    ActualPathReadRegistry432 (actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh).shape Read:=
  ActualPathReadRegistry432.actualOpenReads432 R.plus R.J R.Pc R.minus R.P R.Ep R.Eh

def ActualOldNativeResolvedHeldReads432.pairReads
    {P:ActualOldNativeHeldResolvedWick432 Z n m}(R:ActualOldNativeResolvedHeldReads432 P Read):
    ActualPathReadRegistry432 (actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc).shape Read:=
  ActualPathReadRegistry432.actualPairReads432 R.plus R.J R.Pc R.minus R.P R.M0 R.Mc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFixedShapePathReadsAt432
#print axioms Step17Source.Occupied.Marked.actualOldNativeResolvedHeldFixedReads432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeResolvedHeldReads432.openReads
#print axioms Step17Source.Occupied.Marked.ActualOldNativeResolvedHeldReads432.pairReads
