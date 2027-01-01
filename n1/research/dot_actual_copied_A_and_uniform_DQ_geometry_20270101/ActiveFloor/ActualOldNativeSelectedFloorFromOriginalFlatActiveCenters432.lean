import ActualOldNativeOriginalFlatBoundRebound432
import ActualOldSelectedPhysicalPerturbedFloorRebound432

/-! Original actual selected old full Gram floor from the
constructed physical all-color row patch and same local column
reads, explicit original-output flat reference and curved coefficient
difference. No independent hFlat, hLocal, row/col overlap witness,
or abstract positive Gram floor. The genuine original-frame curved coefficient difference and support, actual fixed stage B cap/delay remain inputs. No hMeasured. Weak perturbation is used ONLY on actual active center and active source columns; other reference matrices are algebraically irrelevant to the physical floor. -/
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
set_option maxHeartbeats 1600000 in
theorem actualOldNativeSelectedFloorFromOriginalFlatActiveCenters432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)
    (cd κ δ lam:ℝ)(hcd:0<cd)(hκ:0<κ)(hδ:0≤δ)(hlam:0<lam)(hlam1:lam≤1)
    (hscale:2*lam*(2*actualOldNativeUniformFlatConstant432 B cd κ)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)≤1)
    (habsorb:(2*actualOldNativeUniformFlatConstant432 B cd κ*
      (3*(actualOldNativeUniformRowCap432 B):ℕ)*(actualOldNativeUniformColCap432 B:ℝ)*δ^2)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)≤1/2)
    (hOutside:∀i j,j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→∀q,
      q∉actualOldNativeSelectedPhysicalColPatch432 hL hNM D i ∨ q∉(Win).active→
      (actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q=0)
    (hDiff:∀i∈(Win).active,∀j,j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,q∈(Win).active→
      |(actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q|≤δ):
    (fullSelectedGram (Win) A-lam•(1:Matrix Col Col ℝ)).PosSemidef:=by
  classical
  let orig:=actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ
  let flat:=fun i:Col=>if i∈(Win).active then orig i else actualFirstSelectedRowMatrix432 Win A
  let rowPatch:Col→Finset RT:=fun i=>actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1
  let colPatch:Col→Finset Col:=actualOldNativeSelectedPhysicalColPatch432 hL hNM D
  let rowAnchor:RT→NativeSite M.val:=actualOldIdentityInputRowAnchor432 L
  let R:ℝ:=actualOldNativeUniformOverlapRadius432 L B
  let C:ℝ:=actualOldNativeUniformFlatConstant432 B cd κ
  let Kr:ℕ:=3*actualOldNativeUniformRowCap432 B
  let Kc:ℕ:=actualOldNativeUniformColCap432 B
  have hC:0<C:=actualOldNativeUniformFlatConstantPos432 B cd κ hcd hκ
  have hrow:∀i j,j∈rowPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1) (rowAnchor j)≤R:=by
    intro i j hj
    exact (actualOldNativeAllColorRowPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 i.1).2 j hj
  have hcol:∀i q,q∈colPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1)
      (nativeCenteredParent (m:=M.val) L q.1.1)≤R:=by
    intro i q hq
    exact (actualOldNativeUniformPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 i).2.2.2 q hq
  have hrowCard:∀i,(rowPatch i).card≤Kr:=fun i=>
    (actualOldNativeAllColorRowPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 i.1).1
  have hcolCard:∀i,(colPatch i).card≤Kc:=fun i=>
    (actualOldNativeUniformPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 i).2.1
  have horig:=actualOldNativeOriginalConstructedFlatBound432 N M L sites r tree hL hNM tag hTree D hRootL hRootR
    B hTreeCap hDcap hPeriod h0 g cd κ hcd hκ
  have hFlat:∀v:Col→ℝ,∀i∈(Win).active,(v i)^2≤C*(∑j∈rowPatch i,((flat i *ᵥ v) j)^2):=by
    intro v i hi
    simpa [flat,hi,orig,C,rowPatch] using horig v i hi
  have hOut':∀i j,j∈rowPatch i→∀q,q∉colPatch i∨q∉(Win).active→
      (actualFirstSelectedRowMatrix432 Win A-flat i) j q=0:=by
    intro i j hj q hq
    by_cases hi:i∈(Win).active
    · simpa [flat,hi,orig] using hOutside i j hj q hq
    · simp [flat,hi]
  have hDiff':∀i j,j∈rowPatch i→∀q∈colPatch i,
      |(actualFirstSelectedRowMatrix432 Win A-flat i) j q|≤δ:=by
    intro i j hj q hq
    by_cases hi:i∈(Win).active
    · by_cases ha:q∈(Win).active
      · simpa [flat,hi,orig] using hDiff i hi j hj q hq ha
      · rw [hOut' i j hj q (Or.inr ha),abs_zero]
        exact hδ
    · simp [flat,hi,hδ]
  exact actualOldSelectedPhysicalPerturbedFloor432 N M L sites r tree hL hNM A rowPatch colPatch flat rowAnchor
    R C δ lam Kr Kc hC hδ hlam hlam1 hscale habsorb hrow hcol hrowCard hcolCard hFlat hOut' hDiff'

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFloorFromOriginalFlatActiveCenters432
