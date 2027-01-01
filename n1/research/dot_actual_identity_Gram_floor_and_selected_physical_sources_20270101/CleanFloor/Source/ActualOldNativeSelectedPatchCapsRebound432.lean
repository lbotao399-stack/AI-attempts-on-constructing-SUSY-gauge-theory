import ActualOldNativeSelectedPatchProfilesRebound432

/-! Actual old fixed-stage uniform patch caps from one physical
upper bound B on all true record radii and the true tree length.
The selected row bank and col bank themselves are constructed,
not quantified arbitrary. This supplies the physical overlap
premises of ActualOldSelectedPhysicalPerturbedFloor432. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H

def actualOldNativeUniformPatchR432(B:ℕ):ℕ:=12*B+1
def actualOldNativeUniformColRadius432(B:ℕ):ℕ:=4*(actualOldNativeUniformPatchR432 B+2)+4+B
def actualOldNativeUniformRowCap432(B:ℕ):ℕ:=6*(2*(actualOldNativeUniformPatchR432 B+2)+1)^4+1
def actualOldNativeUniformColCap432(B:ℕ):ℕ:=12*(2*actualOldNativeUniformColRadius432 B+1)^4
def actualOldNativeUniformOverlapRadius432(L B:ℕ):ℕ:=4*(L-1)+actualOldNativeUniformColRadius432 B

theorem actualOldNativeUniformPatchCaps432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (h0:H)(i:Col):
    let RP:=actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 i
    let CP:=actualOldNativeSelectedPhysicalColPatch432 hL hNM D i
    RP.card≤actualOldNativeUniformRowCap432 B ∧ CP.card≤actualOldNativeUniformColCap432 B ∧
    (∀a∈RP,dist (nativeCenteredParent (m:=M.val) L i.1.1) (actualOldIdentityInputRowAnchor432 L a)≤
      (actualOldNativeUniformOverlapRadius432 L B:ℝ)) ∧
    (∀q∈CP,dist (nativeCenteredParent (m:=M.val) L i.1.1) (nativeCenteredParent (m:=M.val) L q.1.1)≤
      (actualOldNativeUniformOverlapRadius432 L B:ℝ)):=by
  classical
  dsimp only [actualOldNativeSelectedPhysicalRowPatch432,actualOldNativeSelectedPhysicalColPatch432]
  let b:=actualOldLocalPhysicalCoarseBond432 (M:=M) L i.1
  let Rmax:=actualOldNativeUniformPatchR432 B
  let Cmax:=actualOldNativeUniformColRadius432 B
  by_cases hc:crosses L i.1.1 i.1.2
  · rw [if_pos hc,if_pos hc]
    let R:=12*actualOldRecordTreePatchRadius432 (D b)+1
    let C:=max (4*(R+2)+4) (L+actualOldRecordSiteLiftMax432 (D b)+actualFirstRecordPairMax432 (D b))
    have hR:R≤Rmax:=by dsimp [R,Rmax,actualOldNativeUniformPatchR432]; have h:=hDcap b; omega
    have hB:L+actualOldRecordSiteLiftMax432 (D b)+actualFirstRecordPairMax432 (D b)≤B:=by
      have h:=hDcap b; dsimp [actualOldRecordTreePatchRadius432] at h; omega
    have hC:C≤Cmax:=by
      dsimp [C,Cmax,actualOldNativeUniformColRadius432]
      exact max_le (by omega) (by omega)
    have hRoot:=actualOldNativeSelectedCrossingRoots432 hL hNM D hRootL hRootR i.1 hc
    refine ⟨?_,?_,?_,?_⟩
    · have h:=actualOldNativeLocalCrossingPatchCard432 h0 i.2 (D b).rootL R b
      apply h.trans
      unfold actualOldNativeUniformRowCap432
      gcongr
    · have h:=actualOldNativeLocalCrossingColCard432 (D b) R
      apply h.trans
      unfold actualOldNativeUniformColCap432
      change 12*(2*C+1)^4≤12*(2*Cmax+1)^4
      gcongr
    · intro a ha
      have h:=actualOldNativeLocalCrossingRowOverlapAnchor432 L hL hNM tag i.1 h0 i.2 R (D b) hRoot.1 a ha
      apply h.trans
      exact_mod_cast (show 4*(L-1)+4*(R+2)≤actualOldNativeUniformOverlapRadius432 L B by
        unfold actualOldNativeUniformOverlapRadius432 actualOldNativeUniformColRadius432
        omega)
    · intro q hq
      have h:=actualOldNativeCrossingColOverlapAnchor432 L hL hNM tag i.1 (D b) hRoot.1 R q hq
      apply h.trans
      exact_mod_cast (show 4*(L-1)+C≤actualOldNativeUniformOverlapRadius432 L B by
        unfold actualOldNativeUniformOverlapRadius432
        omega)
  · rw [if_neg hc,if_neg hc]
    let R:=12*(4*(L-1))+1
    let C:=4*(R+2)+4
    have hR:R≤Rmax:=by dsimp [R,Rmax,actualOldNativeUniformPatchR432]; omega
    have hC:C≤Cmax:=by dsimp [C,Cmax,actualOldNativeUniformColRadius432]; omega
    refine ⟨?_,?_,?_,?_⟩
    · have h:=actualOldNativeLocalFinePatchCard432 (M:=M) h0 i.2
        (actualOldNativeCenteredRoot432 L hL hNM i.1.1) R
      apply h.trans
      unfold actualOldNativeUniformRowCap432
      apply le_trans _ (Nat.le_succ _)
      gcongr
    · have h:=actualOldNativeLocalDirectColCard432 (actualOldNativeCenteredRoot432 L hL hNM i.1.1) R
      apply h.trans
      unfold actualOldNativeUniformColCap432
      change 12*(2*C+1)^4≤12*(2*Cmax+1)^4
      gcongr
    · intro a ha
      have h:=actualOldNativeLocalInternalRowOverlapAnchor432 L hL hNM tag i.1 h0 i.2 R a ha
      apply h.trans
      exact_mod_cast (show 4*(L-1)+4*(R+2)≤actualOldNativeUniformOverlapRadius432 L B by
        unfold actualOldNativeUniformOverlapRadius432 actualOldNativeUniformColRadius432
        omega)
    · intro q hq
      have h:=actualOldNativeInternalColOverlapAnchor432 L hL hNM tag i.1 R q hq
      apply h.trans
      exact_mod_cast (show 4*(L-1)+C≤actualOldNativeUniformOverlapRadius432 L B by
        unfold actualOldNativeUniformOverlapRadius432
        omega)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformPatchCaps432
