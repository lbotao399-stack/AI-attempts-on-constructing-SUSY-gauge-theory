import ActualOldNativeRegisteredMStructuralCore432
import ActualOldNativeRegisteredDynamicRawRead432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{K:Type}[Fintype K]
local notation "F" => RegisteredFace n
local notation "B" => Link m
local notation "C" => RegisteredFace m
local notation "IR" => InputRow F B
local notation "DT" => HistTwo⊕HistTwo
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site m→TagA) (b:Link m→TagB) (hδ:G.δQ≤1)
variable (X : @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) (RegisteredFace m) K n m)
variable (Fell:FlatSymbol HistTwo HistTwo) (L:ℕ) (hL:0<L) (R:ℕ)
variable (Fmf:LiftVector→FlatSymbol DT DT) (Fmn:FlatSymbol (Fin 4) DT) (Ubar:Config n)
local notation "Base" => ({ X with M := actualOldNativeRegisteredM432 L hL R Fmf Fmn Ubar X.V })
variable (U V:Config n)
local notation "D" => (actualOldNativeHeldRegisteredInput432 G a b hδ Base Fell R U).eval
local notation "E" => (actualOldNativeHeldRegisteredInput432 G a b hδ Base Fell R V).eval
def actualOldNativeRegisteredDynamicMismatchReads432(q:C):Finset (Link n):=by
  classical
  exact (Finset.univ.filter fun i:IR=>actualOldNativeRegisteredMStructural432 L hL R i (q,0,0)).biUnion
    (actualOldNativeRegisteredDynamicInputRead432 G R)

theorem actualOldNativeRegisteredDynamicMismatchReadEq432(q:C)
    (h:∀e∈actualOldNativeRegisteredDynamicMismatchReads432 G L hL R q,U e=V e):
    mismatchEnergy D q=mismatchEnergy E q:=by
  classical
  apply actualOldNativeHeldMismatchEnergyReadEq432 D E
    (actualOldNativeRegisteredHeldFixedRows432 G a b hδ Base Fell R U V) q
    (fun i=>actualOldNativeRegisteredMStructural432 L hL R i (q,0,0))
  · intro i i0 c hc
    have hC:¬actualOldNativeRegisteredMStructural432 L hL R i (q,i0,c):=by
      cases i <;> exact hc
    exact actualOldNativeRegisteredMStructuralZero432 L hL R Fmf Fmn Ubar X.V i (q,i0,c) hC
  · intro i hi
    apply actualOldNativeRegisteredDynamicInputReadEq432
    intro e he
    apply h e
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he⟩

-- Exact z-varying subset of the original complete physical six-row packet:
-- fixed-source coarse/compl/defect entries still keep their full graph reads.
def actualOldNativeRegisteredDynamicRawEnergyReads432:RawRow F B C K→Finset (Link n)
  | .inl p=>actualOldNativeRegisteredDynamicFineEnergyReads432 X R p
  | .inr (.inl e)=>actualOldNativeRawFullBondReads432 G e
  | .inr (.inr (.inl _))=>∅
  | .inr (.inr (.inr (.inl q)))=>actualOldNativeRegisteredDynamicMismatchReads432 G L hL R q
  | .inr (.inr (.inr (.inr (.inl _))))=>∅
  | .inr (.inr (.inr (.inr (.inr _))))=>∅

theorem actualOldNativeRegisteredDynamicRawEnergyReadEq432(p:RawRow F B C K)
    (h:∀e∈actualOldNativeRegisteredDynamicRawEnergyReads432 G X L hL R p,U e=V e):
    rawValue D p=rawValue E p:=by
  rcases p with p|e|q|q|k|q
  · exact actualOldNativeRegisteredDynamicFineEnergyReadEq432 G a b hδ Base Fell R U V p h
  · exact actualOldNativeRegisteredDynamicNoiseEnergyReadEq432 G a b hδ Base Fell R U V e h
  · exact actualOldNativeHeldCoarseEnergyReadEq432 D E
      (actualOldNativeRegisteredHeldFixedRows432 G a b hδ Base Fell R U V) q
  · exact actualOldNativeRegisteredDynamicMismatchReadEq432 G a b hδ X Fell L hL R Fmf Fmn Ubar U V q h
  · exact actualOldNativeHeldComplementEnergyReadEq432 D E
      (actualOldNativeRegisteredHeldFixedRows432 G a b hδ Base Fell R U V) k
  · exact actualOldNativeHeldDefectEnergyReadEq432 D E
      (actualOldNativeRegisteredHeldFixedRows432 G a b hδ Base Fell R U V) q
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredDynamicMismatchReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredDynamicRawEnergyReadEq432
