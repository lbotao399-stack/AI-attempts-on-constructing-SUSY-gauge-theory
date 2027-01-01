import Step05ActualFirstSignedChosenInnerSeedCount432

/-! Actual original one inner chosen payload count. Only the local
payload needs nonzero chosen-profile lower bounds, not exterior seeds
in other full components. Same physical signed map and count. -/
noncomputable section
namespace XuGap.ActualAnchoredInnerChosenCount851
open ActualInnerOwnerRefinement851 ActualChosenSeedSector851 ActualLocalOwnerRawSeed851
  ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851
variable {Y F B C K Flag:Type}[PseudoMetricSpace Y][Fintype Y]
 [Fintype F][Fintype B][Fintype C][Fintype K][Fintype Flag]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (sites:actualChosenSeeds Sf Sn Bad→Finset Y)(r:ℝ)(A:ActualInnerComponent sites r)
theorem actualSignedAnchoredChosenCountLocalPayload432
    (ef:Equiv.Perm F)(eb:Equiv.Perm B)(hr:0≤r)
    (fine:F→Y)(noise:B→Y)(flag:Flag→Y)
    (hAnchor:∀s:actualChosenSeeds Sf Sn Bad,
      (Sum.elim fine (Sum.elim noise flag))
        (actualPhysicalChannelPayloadEquiv432 ef eb s.val)∈sites s)
    (δ W:ℝ)
    (hf:∀p:F,.inl p∈payload Sf Sn Bad sites r A→δ*X.t≤chord (X.fineGroup (ef p)))
    (hn:∀b:B,.inr (.inl b)∈payload Sf Sn Bad sites r A→W*X.t≤chord (X.noiseGroup (eb b))):
    let Q:=actualPhysicalChannelPayload432 Sf Sn Bad sites r A ef eb
    (actualInnerSeeds sites r A).card≤
      actualN X (rawOwned (actualInnerMask sites r A) fine)
        (rawOwned (actualInnerMask sites r A) noise) Q.toRight.toRight δ W:=by
  classical
  let E:=actualPhysicalChannelPayloadEquiv432 ef eb
  let Q:=actualPhysicalChannelPayload432 Sf Sn Bad sites r A ef eb
  have hOwned (l:F⊕(B⊕Flag))(hl:l∈Q):
      actualInnerMask sites r A (Sum.elim fine (Sum.elim noise flag) l)=true:=by
    obtain ⟨l0,hl0,he⟩:=Finset.mem_map.mp hl
    obtain ⟨s,hs,hs0⟩:=Finset.mem_map.mp hl0
    change s.val=l0 at hs0
    subst l0
    change E s.val=l at he
    subst l
    exact (actualInnerMaskMem sites r A _).mpr ⟨s,(Finset.mem_filter.mp hs).2,
      _,hAnchor s,by rw [dist_self];positivity⟩
  have hAf:Q.toLeft⊆rawOwned (actualInnerMask sites r A) fine:=by
    intro p hp
    have hh:Sum.inl p∈Q:=by simpa using hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOwned _ hh⟩
  have hAb:Q.toRight.toLeft⊆rawOwned (actualInnerMask sites r A) noise:=by
    intro b hb
    have hh:Sum.inr(Sum.inl b)∈Q:=by simpa using hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOwned _ hh⟩
  have hpLower:∀p∈Q.toLeft,δ*X.t≤chord (X.fineGroup p):=by
    intro p hp
    have hpQ:Sum.inl p∈Q:=by simpa using hp
    obtain ⟨l,hl,he⟩:=Finset.mem_map.mp hpQ
    have hsub:=payloadSubset Sf Sn Bad sites r A hl
    cases l with
    | inl q=>
      have hq:q∈Sf:=by simpa [actualChosenSeeds] using hsub
      change Sum.inl (ef q)=Sum.inl p at he
      have hqp:=Sum.inl.inj he
      rw [←hqp];exact hf q hl
    | inr l=>simp [actualPhysicalChannelPayloadEquiv432] at he
  have hbLower:∀b∈Q.toRight.toLeft,W*X.t≤chord (X.noiseGroup b):=by
    intro b hb
    have hbQ:Sum.inr(Sum.inl b)∈Q:=by simpa using hb
    obtain ⟨l,hl,he⟩:=Finset.mem_map.mp hbQ
    have hsub:=payloadSubset Sf Sn Bad sites r A hl
    rcases l with q|(q|g)
    · simp [actualPhysicalChannelPayloadEquiv432] at he
    · have hq:q∈Sn:=by simpa [actualChosenSeeds] using hsub
      change Sum.inr(Sum.inl (eb q))=Sum.inr(Sum.inl b) at he
      have hqb:=Sum.inl.inj (Sum.inr.inj he)
      rw [←hqb];exact hn q hl
    · simp [actualPhysicalChannelPayloadEquiv432] at he
  have hQ:actualChosenSeeds Q.toLeft Q.toRight.toLeft Q.toRight.toRight=Q:=by
    unfold actualChosenSeeds
    rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]
  have hh:=actualListedCountNativeSuperset X Q.toLeft
    (rawOwned (actualInnerMask sites r A) fine) Q.toRight.toLeft
    (rawOwned (actualInnerMask sites r A) noise) Q.toRight.toRight δ W hAf hAb hpLower hbLower
  rw [hQ,actualPhysicalChannelPayloadCard432 Sf Sn Bad sites r A ef eb] at hh
  exact hh

end XuGap.ActualAnchoredInnerChosenCount851
#print axioms XuGap.ActualAnchoredInnerChosenCount851.actualSignedAnchoredChosenCountLocalPayload432