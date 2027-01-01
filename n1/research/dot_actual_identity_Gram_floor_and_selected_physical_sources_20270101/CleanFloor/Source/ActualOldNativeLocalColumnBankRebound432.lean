import ActualOldNativeDirectFaceReadCoreRebound432

/-! Actual local column patch from true original direct physical
fine row reads, plus same actual rooted protected record complete
read roster. No numerical support pruning and no global raw
volume count. All three color slots remain. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldNativeLocalDirectLinkBank432(x:Site N.val)(R:ℕ):Finset (Link N.val):=
  (actualOldNativeLocalRegisteredFaceBank432 x R).biUnion actualOldOrdinaryFacePotential432

theorem actualOldNativeLocalDirectLinkReach432(x:Site N.val)(R:ℕ)(e:Link N.val)
    (he:e∈actualOldNativeLocalDirectLinkBank432 x R):
    actualOldNativeReach432 x e.1 (4*(R+2)+4)∧
      actualOldNativeReach432 x (advance e.1 e.2) (4*(R+2)+4):=by
  obtain ⟨f,hf,hread⟩:=Finset.mem_biUnion.mp he
  have hroot:=actualOldNativeRegisteredFaceAnchorReach432 x R f hf
  have h:=actualOldDirectFaceReadReach432 f e hread
  exact ⟨actualOldNativeReachTrans432 _ _ _ _ _ hroot h.1,
    actualOldNativeReachTrans432 _ _ _ _ _ hroot h.2⟩

def actualOldNativeLocalDirectColBank432(x:Site N.val)(R:ℕ):Finset (Link N.val×Fin 3):=
  (actualOldNativeLocalDirectLinkBank432 x R).product Finset.univ

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
def actualOldNativeLocalCrossingLinkBank432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(R:ℕ):
    Finset (Link N.val):=
  actualOldNativeLocalDirectLinkBank432 D.rootL R∪
    actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis

def actualOldNativeLocalCrossingColBank432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(R:ℕ):
    Finset (Link N.val×Fin 3):=
  (actualOldNativeLocalCrossingLinkBank432 D R).product Finset.univ

theorem actualOldNativeLocalCrossingLinkReach432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(R:ℕ)(e:Link N.val)
    (he:e∈actualOldNativeLocalCrossingLinkBank432 D R):
    let B:=max (4*(R+2)+4) (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D)
    actualOldNativeReach432 D.rootL e.1 B∧actualOldNativeReach432 D.rootL (advance e.1 e.2) B:=by
  dsimp only
  rcases Finset.mem_union.mp he with hf|hf
  · have h:=actualOldNativeLocalDirectLinkReach432 D.rootL R e hf
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h.1 (le_max_left _ _),
      actualOldNativeReachMonotone432 _ _ _ _ h.2 (le_max_left _ _)⟩
  · have h:=actualOldNativeProtectedRecordReadReach432 D e hf
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h.1 (le_max_right _ _),
      actualOldNativeReachMonotone432 _ _ _ _ h.2 (le_max_right _ _)⟩

theorem actualOldNativeLocalColBankCardFromReach432
    (P:Finset (Link N.val×Fin 3))(x:Site N.val)(B:ℕ)
    (h:∀q∈P,actualOldNativeReach432 x q.1.1 B):
    P.card≤12*(2*B+1)^4:=by
  classical
  let S:Finset (Link N.val×Fin 3):=((actualOldLocalLiftBoxSites432 x B).product
    (Finset.univ:Finset (Fin 4))).product (Finset.univ:Finset (Fin 3))
  have hsub:P⊆S:=by
    intro q hq
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_product.mpr ⟨actualOldLocalReachInLiftBox432 x q.1.1 B (h q hq),Finset.mem_univ _⟩,Finset.mem_univ _⟩
  calc
    P.card≤S.card:=Finset.card_le_card hsub
    _=12*(actualOldLocalLiftBoxSites432 x B).card:=by simp [S]; omega
    _≤_:=Nat.mul_le_mul_left _ (actualOldLocalLiftBoxCard432 x B)

theorem actualOldNativeLocalDirectColCard432(x:Site N.val)(R:ℕ):
    (actualOldNativeLocalDirectColBank432 x R).card≤12*(2*(4*(R+2)+4)+1)^4:=by
  apply actualOldNativeLocalColBankCardFromReach432 _ x _
  intro q hq
  exact (actualOldNativeLocalDirectLinkReach432 x R q.1 (Finset.mem_product.mp hq).1).1

theorem actualOldNativeLocalCrossingColCard432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(R:ℕ):
    (actualOldNativeLocalCrossingColBank432 D R).card≤
      12*(2*(max (4*(R+2)+4) (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D))+1)^4:=by
  apply actualOldNativeLocalColBankCardFromReach432 _ D.rootL _
  intro q hq
  exact (actualOldNativeLocalCrossingLinkReach432 D R q.1 (Finset.mem_product.mp hq).1).1

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalDirectColCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalCrossingColCard432
