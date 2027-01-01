import ActualOldNativeSelectedFloorFromOriginalFlatActiveCenters432
import ActualOldNativeSelectedFloorUniformConstants432

/-! The same original full selected Gram lower floor with all numeric
absorption constants chosen on the actual finite patch before the torus,
not fitted after seeing its volume or row bank. The physical curved
coefficient closeness and exact support must be registered on these
actual local patches. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][Fintype H][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
local instance : DecidableEq RT:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

set_option maxHeartbeats 2400000 in
theorem actualOldNativeSelectedFloorUniformPhysicalActiveCenters432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)
    (cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hOutside:∀i j,j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→∀q,
      q∉actualOldNativeSelectedPhysicalColPatch432 hL hNM D i ∨ q∉(Win).active→
      (actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q=0)
    (hDiff:∀i∈(Win).active,∀j,j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,q∈(Win).active→
      |(actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q|≤actualOldNativeUniformFloorDelta432 L B cd κ):
    (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 L B cd κ•(1:Matrix Col Col ℝ)).PosSemidef:=by
  obtain ⟨hlam,hlam1,hδ,_,hscale,habsorb⟩:=actualOldNativeSelectedFloorUniformConstants432 L B cd κ hcd hκ
  exact actualOldNativeSelectedFloorFromOriginalFlatActiveCenters432 N M L sites r tree hL hNM tag hTree D hRootL hRootR B hTreeCap hDcap
    hPeriod h0 g A cd κ (actualOldNativeUniformFloorDelta432 L B cd κ) (actualOldNativeUniformFloorLambda432 L B cd κ)
    hcd hκ hδ.le hlam hlam1 hscale habsorb hOutside hDiff
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFloorUniformPhysicalActiveCenters432
