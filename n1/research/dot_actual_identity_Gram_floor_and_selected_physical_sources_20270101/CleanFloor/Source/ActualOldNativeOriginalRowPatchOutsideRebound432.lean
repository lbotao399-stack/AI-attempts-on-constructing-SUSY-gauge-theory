import ActualOldNativeOriginalFlatSupportRebound432

/-! Explicit original-output flat matrix support is exact local
physical support, preserved by inverse three-color output
rotation. Outside inactive columns and direct face or same
actual D complete reads, every coefficient is zero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualReplicaParent851 XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
local instance : DecidableEq RT:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree


set_option maxHeartbeats 1200000 in
theorem actualOldNativeOriginalRowPatchOutside432
    (hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)(cd κ:ℝ)
    (hFine:∀f:RegisteredFace N.val,∀c:Fin 3,∀q:Col,
      q.1∉actualOldOrdinaryFacePotential432 f→A.L (h0,.inl (f,0,c)) q=0)
    (hNoise:∀b:Link M.val,∀c:Fin 3,∀q:Col,
      q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis→
      A.L (h0,.inr (b,c)) q=0)
    (i:Col)(j:RT)(hj:j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1)
    (q:Col)(hq:q∉actualOldNativeSelectedPhysicalColPatch432 hL hNM D i∨q∉(Win).active):
    (actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432
      (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q=0:=by
  obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp hj
  let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
  have hf:(∀f:RegisteredFace N.val,∀c:Fin 3,
      (q.1∉actualOldOrdinaryFacePotential432 f∨q∉(Win).active)→
      (actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432
        (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) (h0,.inl (f,0,c)) q=0):=by
    intro f c h
    rw [Matrix.sub_apply,actualOldNativeOriginalFineOutside432 N M L sites r tree D h0 g cd κ i f c q h,sub_zero]
    rcases h with h|h
    · simp [actualFirstSelectedRowMatrix432,Windows.coeff,hFine f c q h]
    · simp [actualFirstSelectedRowMatrix432,Windows.coeff,h]
  have hn:(∀b:Link M.val,∀c:Fin 3,
      (q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis∨q∉(Win).active)→
      (actualFirstSelectedRowMatrix432 Win A-actualOldNativeConstructedOriginalFlatMatrix432
        (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) (h0,.inr (b,c)) q=0):=by
    intro b c h
    rw [Matrix.sub_apply,actualOldNativeOriginalNoiseOutside432 N M L sites r tree hL D h0 g cd κ i b c q h,sub_zero]
    rcases h with h|h
    · simp [actualFirstSelectedRowMatrix432,Windows.coeff,hNoise b c q h]
    · simp [actualFirstSelectedRowMatrix432,Windows.coeff,h]
  by_cases hx:crosses L i.1.1 i.1.2
  · have hc':j∈actualOldIdentityCrossingPatchRows432 h0 c
        (actualOldNativeLocalRegisteredFaceBank432 (D b).rootL (12*actualOldRecordTreePatchRadius432 (D b)+1)) b:=by
      simpa [actualOldNativeSelectedPhysicalRowPatch432,hx,b] using hc
    rcases Finset.mem_insert.mp hc' with he|he
    · rw [he]
      apply hn
      rcases hq with h|h
      · left
        intro hread
        apply h
        simp only [actualOldNativeSelectedPhysicalColPatch432,hx,if_true]
        exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ hread,Finset.mem_univ _⟩
      · exact Or.inr h
    · obtain ⟨f,hfmem,heq⟩:=Finset.mem_map.mp he
      rw [←heq]
      apply hf
      rcases hq with h|h
      · left
        intro hread
        apply h
        simp only [actualOldNativeSelectedPhysicalColPatch432,hx,if_true]
        exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f,hfmem,hread⟩),Finset.mem_univ _⟩
      · exact Or.inr h
  · have hc':j∈actualOldIdentityFinePatchRows432 h0 c
        (actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM i.1.1)
          (12*(4*(L-1))+1)):=by
      simpa [actualOldNativeSelectedPhysicalRowPatch432,hx,b] using hc
    obtain ⟨f,hfmem,heq⟩:=Finset.mem_map.mp hc'
    rw [←heq]
    apply hf
    rcases hq with h|h
    · left
      intro hread
      apply h
      simp only [actualOldNativeSelectedPhysicalColPatch432,hx,if_false]
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hfmem,hread⟩,Finset.mem_univ _⟩
    · exact Or.inr h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalRowPatchOutside432
