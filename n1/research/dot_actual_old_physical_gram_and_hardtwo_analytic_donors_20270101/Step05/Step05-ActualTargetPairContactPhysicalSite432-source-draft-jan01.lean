import NativeCenteredPair

/-! Literal original paired contact is confined to one physical
MID site. The actual paired partner is not a second gauge read. -/
noncomputable section
namespace Step17Source.Occupied.NativePair
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2FieldColumn
open Step17Source.Occupied.Reindex

theorem actualPairToSlot_partner_site432 (n:ℕ)
    (i:PairSlot (pairCount n)) :
    (pairToSlot n (partner i)).1=(pairToSlot n i).1 := by
  rcases i with ⟨a,b⟩
  rfl

theorem actualPairedBasisContact_nonzero_partner432 {p:ℕ}
    (plus:Fin p→Bool)(i j:PairSlot p)
    (h:contactB plus (basisVec i) (basisVec j)≠0) :
    j=partner i := by
  by_contra hn
  apply h
  rw [contactB_basis_proj,LinearMap.smul_apply,LinearMap.proj_apply]
  simp [basisVec,Pi.single_apply,Ne.symm hn]

theorem actualTargetPairContact_nonzero_site432 (N:ℕ+)
    (p q:Paper.Component N)
    (h:contactB (nativePlus N.val) (basisVec (targetPairIndex N p))
      (basisVec (targetPairIndex N q))≠0) :
    p.1=q.1 := by
  have hp:=actualPairedBasisContact_nonzero_partner432 _ _ _ h
  have heq:∀x:Paper.Component N,
      slotEquiv N (targetCut N) (pairToSlot N.val (targetPairIndex N x))=x := by
    intro x
    simp [targetPairIndex]
  calc
    p.1=(slotEquiv N (targetCut N) (pairToSlot N.val (targetPairIndex N p))).1 :=
      congrArg Prod.fst (heq p).symm
    _=(slotEquiv N (targetCut N) (pairToSlot N.val (targetPairIndex N q))).1 := by
      rw [hp]
      change siteEquiv N (targetCut N) (pairToSlot N.val (targetPairIndex N p)).1 =
        siteEquiv N (targetCut N) (pairToSlot N.val (partner (targetPairIndex N p))).1
      rw [actualPairToSlot_partner_site432]
    _=q.1 := congrArg Prod.fst (heq q)

end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.actualTargetPairContact_nonzero_site432
