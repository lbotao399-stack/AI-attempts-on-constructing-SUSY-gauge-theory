import ActualOldNativeSelectedPatchCapsRebound432

/-! Full physical link color norm: union over three distinct
actual identity-channel row color subpatches. The curved
common gauge may rotate colors; a scalar component is not
claimed invariant. Existing row and column geometry remains. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq RT:=Classical.decEq _

def actualOldInputRowColor432(a:RT):Fin 3:=
  match a.2 with
  | .inl (f,i,c)=>c
  | .inr (b,c)=>c

theorem actualOldIdentityFinePatchColor432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))
    (a:RT)(ha:a∈actualOldIdentityFinePatchRows432 h0 c P):
    actualOldInputRowColor432 a=c:=by
  obtain ⟨f,_,he⟩:=Finset.mem_map.mp ha
  rw [←he]
  rfl

theorem actualOldIdentityCrossingPatchColor432(h0:H)(c:Fin 3)(P:Finset (RegisteredFace N.val))(b:Link M.val)
    (a:RT)(ha:a∈actualOldIdentityCrossingPatchRows432 h0 c P b):
    actualOldInputRowColor432 a=c:=by
  unfold actualOldIdentityCrossingPatchRows432 at ha
  rcases Finset.mem_insert.mp ha with ha|ha
  · rw [ha]; rfl
  · exact actualOldIdentityFinePatchColor432 h0 c P a ha

theorem actualOldSelectedPhysicalRowPatchColor432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(e:Link N.val)(c:Fin 3)(a:RT)
    (ha:a∈actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (e,c)):
    actualOldInputRowColor432 a=c:=by
  unfold actualOldNativeSelectedPhysicalRowPatch432 at ha
  split at ha
  · exact actualOldIdentityCrossingPatchColor432 _ _ _ _ _ ha
  · exact actualOldIdentityFinePatchColor432 _ _ _ _ ha

def actualOldNativeAllColorRowPatch432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(e:Link N.val):Finset RT:=
  Finset.univ.biUnion (fun c:Fin 3=>actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (e,c))

theorem actualOldNativeAllColorRowPatchSum432
    (hL:0<L)(hNM:N.val=L*M.val)(D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(e:Link N.val)(v:RT→ℝ):
    ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 e,(v a)^2=
      ∑c:Fin 3,∑a∈actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (e,c),(v a)^2:=by
  unfold actualOldNativeAllColorRowPatch432
  apply Finset.sum_biUnion
  intro c hc d hd hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne ((actualOldSelectedPhysicalRowPatchColor432 hL hNM D h0 e c a ha).symm.trans
    (actualOldSelectedPhysicalRowPatchColor432 hL hNM D h0 e d a hb))

theorem actualOldNativeAllColorRowPatchCaps432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=XuGap.ActualRepairCompatiblePair851.fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=XuGap.ActualRepairCompatiblePair851.fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (h0:H)(e:Link N.val):
    let RP:=actualOldNativeAllColorRowPatch432 hL hNM D h0 e
    RP.card≤3*actualOldNativeUniformRowCap432 B ∧
    (∀a∈RP,dist (nativeCenteredParent (m:=M.val) L e.1) (actualOldIdentityInputRowAnchor432 L a)≤
      (actualOldNativeUniformOverlapRadius432 L B:ℝ)):=by
  dsimp only
  constructor
  · unfold actualOldNativeAllColorRowPatch432
    calc
      _≤∑c:Fin 3,(actualOldNativeSelectedPhysicalRowPatch432 hL hNM D h0 (e,c)).card:=Finset.card_biUnion_le
      _≤∑c:Fin 3,actualOldNativeUniformRowCap432 B:=Finset.sum_le_sum (fun c _=>
        (actualOldNativeUniformPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 (e,c)).1)
      _=_:=by simp
  · intro a ha
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp ha
    exact (actualOldNativeUniformPatchCaps432 hL hNM tag D hRootL hRootR B hTreeCap hDcap h0 (e,c)).2.2.1 a hc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllColorRowPatchSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllColorRowPatchCaps432
