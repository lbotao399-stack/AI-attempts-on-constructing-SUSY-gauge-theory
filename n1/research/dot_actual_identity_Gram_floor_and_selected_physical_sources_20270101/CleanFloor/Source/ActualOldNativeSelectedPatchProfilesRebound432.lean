import ActualOldNativeLocalRowOverlapRebound432
import ActualOldNativeSelectedFlatActionPointwiseRebound432

/-! Original old local row/column patches, selected from actual
native physical crossing predicate. Every crossing uses literal
positive coarse bond (parent(e),axis) and that SAME D record,
not an independently chosen noise row. The finite true geometry
is constructed uniformly by a supplied physical record radius cap
at this fixed old stage. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RType"=>ActualOldIdentityInputRow432 N M H

def actualOldLocalPhysicalCoarseBond432(L:ℕ)(e:Link N.val):Link M.val:=
  (physicalParent L e.1,e.2)

def actualOldNativeSelectedPhysicalRowPatch432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(i:Col):Finset RType:=by
  classical
  let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
  exact if crosses L i.1.1 i.1.2 then
    actualOldIdentityCrossingPatchRows432 h0 i.2
      (actualOldNativeLocalRegisteredFaceBank432 (D b).rootL
        (12*actualOldRecordTreePatchRadius432 (D b)+1)) b
    else actualOldIdentityFinePatchRows432 h0 i.2
      (actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM i.1.1)
        (12*(4*(L-1))+1))

def actualOldNativeSelectedPhysicalColPatch432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (i:Col):Finset Col:=by
  classical
  let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
  exact if crosses L i.1.1 i.1.2 then
    actualOldNativeLocalCrossingColBank432 (D b) (12*actualOldRecordTreePatchRadius432 (D b)+1)
    else actualOldNativeLocalDirectColBank432 (actualOldNativeCenteredRoot432 L hL hNM i.1.1)
        (12*(4*(L-1))+1)

theorem actualOldNativeSelectedCrossingRoots432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (e:Link N.val)(hc:crosses L e.1 e.2):
    let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L e
    (D b).rootL=actualOldNativeCenteredRoot432 L hL hNM e.1∧
    (D b).rootR=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2):=by
  dsimp only [actualOldLocalPhysicalCoarseBond432]
  constructor
  · rw [hRootL]; rfl
  · rw [hRootR]; unfold actualOldNativeCenteredRoot432; rw [physicalParentAdvance L hNM e.1 e.2,if_pos hc]

theorem actualOldNativeSelectedInternalParent432
    (hNM:N.val=L*M.val)(e:Link N.val)(hc:¬crosses L e.1 e.2):
    physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2):=by
  rw [physicalParentAdvance L hNM e.1 e.2,if_neg hc]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedCrossingRoots432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedInternalParent432
