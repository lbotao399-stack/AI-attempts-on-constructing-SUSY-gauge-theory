import ActualOldNativeOriginalRowPatchOutsideRebound432

/-! Reassemble the local quantitative selected-row perturbation from the
literal positive fine and protected noise rows on the same all-color
physical patch. Inactive columns vanish by the exact original mask.
No unrelated selected row enters the local error budget. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualReplicaParent851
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
theorem actualOldNativeSelectedRowPatchDelta432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)(cd κ δ:ℝ)(hδ:0≤δ)
    (hFine:∀f:RegisteredFace N.val,∀c:Fin 3,∀q:Col,
      q.1∉actualOldOrdinaryFacePotential432 f→A.L (h0,.inl (f,0,c)) q=0)
    (hNoise:∀b:Link M.val,∀c:Fin 3,∀q:Col,
      q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis→
      A.L (h0,.inr (b,c)) q=0)
    (hFineΔ:∀i f c, (h0,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i, q∈(Win).active→
      |A.L (h0,.inl (f,0,c)) q-
        actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i (h0,.inl (f,0,c)) q|≤δ)
    (hNoiseΔ:∀i b c,(h0,.inr (b,c))∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,q∈(Win).active→
      |A.L (h0,.inr (b,c)) q-
        actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i (h0,.inr (b,c)) q|≤δ):
    ∀i j,j∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,
      |(actualFirstSelectedRowMatrix432 Win A-
        actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q|≤δ:=by
  classical
  intro i j hj q hq
  by_cases ha:q∈(Win).active
  · obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp hj
    let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
    have hf:∀f,(h0,.inl (f,0,c))=j→
        |(actualFirstSelectedRowMatrix432 Win A-
          actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i) j q|≤δ:=by
      intro f he
      rw [←he] at hj ⊢
      simpa only [Matrix.sub_apply,actualFirstSelectedRowMatrix432,Windows.coeff,ha,if_true] using hFineΔ i f c hj q hq ha
    by_cases hx:crosses L i.1.1 i.1.2
    · have hc':j∈actualOldIdentityCrossingPatchRows432 h0 c
          (actualOldNativeLocalRegisteredFaceBank432 (D b).rootL (12*actualOldRecordTreePatchRadius432 (D b)+1)) b:=by
        simpa [actualOldNativeSelectedPhysicalRowPatch432,hx,b] using hc
      rcases Finset.mem_insert.mp hc' with he|he
      · rw [he] at hj ⊢
        simpa only [Matrix.sub_apply,actualFirstSelectedRowMatrix432,Windows.coeff,ha,if_true] using hNoiseΔ i b c hj q hq ha
      · obtain ⟨f,_,heq⟩:=Finset.mem_map.mp he
        exact hf f heq
    · have hc':j∈actualOldIdentityFinePatchRows432 h0 c
          (actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM i.1.1)
            (12*(4*(L-1))+1)):=by
        simpa [actualOldNativeSelectedPhysicalRowPatch432,hx,b] using hc
      obtain ⟨f,_,heq⟩:=Finset.mem_map.mp hc'
      exact hf f heq
  · rw [actualOldNativeOriginalRowPatchOutside432 N M L sites r tree hL hNM D h0 g A cd κ hFine hNoise i j hj q (Or.inr ha),abs_zero]
    exact hδ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedRowPatchDelta432
