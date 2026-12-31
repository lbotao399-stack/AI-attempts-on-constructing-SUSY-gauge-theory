import OriginalActualInnerChosenPhysicalCount851
import OriginalActualOwnerEnergyBinding851

/-! Original chosen seed count at actual physical anchors. Unlike the
ordinary centered-parent specialization, this works at the first
literal compound hard-two chart: the supplied anchor is a member of
the actual physical incidence set of *that same* chosen seed. Source only. -/
namespace XuGap.ActualAnchoredInnerChosenCount851
open ActualInnerOwnerRefinement851 ActualChosenSeedSector851 ActualLocalOwnerRawSeed851
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851
noncomputable section
variable {Y F B C K Flag:Type}[PseudoMetricSpace Y][Fintype Y]
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (sites:actualChosenSeeds Sf Sn Bad→Finset Y)
variable (r:ℝ)(A:ActualInnerComponent sites r)

def payload:Finset (F⊕(B⊕Flag)):=
  (actualInnerSeeds sites r A).map ⟨Subtype.val,Subtype.val_injective⟩

theorem payloadCard:
    (payload Sf Sn Bad sites r A).card=(actualInnerSeeds sites r A).card:=
  Finset.card_map _

theorem payloadSubset:
    payload Sf Sn Bad sites r A⊆actualChosenSeeds Sf Sn Bad:=by
  intro l hl
  obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hl
  exact s.property

theorem anchorOwned (hr:0≤r)(anchor:F⊕(B⊕Flag)→Y)
    (ha:∀ s:actualChosenSeeds Sf Sn Bad,anchor s.val∈sites s)
    {l:F⊕(B⊕Flag)}(hl:l∈payload Sf Sn Bad sites r A):
    actualInnerMask sites r A (anchor l)=true:=by
  classical
  obtain ⟨s,hs,he⟩:=Finset.mem_map.mp hl
  change s.val=l at he
  subst l
  apply (actualInnerMaskMem sites r A _).mpr
  exact ⟨s,(Finset.mem_filter.mp hs).2,anchor s.val,ha s,by rw [dist_self]; linarith⟩

theorem actualAnchoredChosenCountNativeSuperset (hr:0≤r)
    (fine:F→Y)(noise:B→Y)(flag:Flag→Y)
    (ha:∀ s:actualChosenSeeds Sf Sn Bad,
       Sum.elim fine (Sum.elim noise flag) s.val∈sites s)
    (δ W:ℝ)
    (hf:∀ p∈Sf,δ*X.t≤chord (X.fineGroup p))
    (hn:∀ b∈Sn,W*X.t≤chord (X.noiseGroup b)):
    let Q:=payload Sf Sn Bad sites r A
    (actualInnerSeeds sites r A).card≤
       actualN X (rawOwned (actualInnerMask sites r A) fine)
          (rawOwned (actualInnerMask sites r A) noise) Q.toRight.toRight δ W:=by
  classical
  let Q:=payload Sf Sn Bad sites r A
  have hsub:=payloadSubset Sf Sn Bad sites r A
  have hSf:Q.toLeft⊆Sf:=by
    intro p hp
    have hh:Sum.inl p∈Q:=by simpa using hp
    simpa [actualChosenSeeds] using hsub hh
  have hSn:Q.toRight.toLeft⊆Sn:=by
    intro b hb
    have hh:Sum.inr (Sum.inl b)∈Q:=by simpa using hb
    simpa [actualChosenSeeds] using hsub hh
  have hAf:Q.toLeft⊆rawOwned (actualInnerMask sites r A) fine:=by
    intro p hp
    have hh:Sum.inl p∈Q:=by simpa using hp
    have ho:=anchorOwned Sf Sn Bad sites r A hr (Sum.elim fine (Sum.elim noise flag)) ha hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩
  have hAb:Q.toRight.toLeft⊆rawOwned (actualInnerMask sites r A) noise:=by
    intro b hb
    have hh:Sum.inr (Sum.inl b)∈Q:=by simpa using hb
    have ho:=anchorOwned Sf Sn Bad sites r A hr (Sum.elim fine (Sum.elim noise flag)) ha hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩
  have hQ:actualChosenSeeds Q.toLeft Q.toRight.toLeft Q.toRight.toRight=Q:=by
    unfold actualChosenSeeds
    rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]
  have hh:=actualListedCountNativeSuperset X Q.toLeft (rawOwned (actualInnerMask sites r A) fine)
    Q.toRight.toLeft (rawOwned (actualInnerMask sites r A) noise) Q.toRight.toRight δ W
    hAf hAb (fun p hp=>hf p (hSf hp)) (fun b hb=>hn b (hSn hb))
  rw [hQ,payloadCard Sf Sn Bad sites r A] at hh
  exact hh
end
end XuGap.ActualAnchoredInnerChosenCount851
#print axioms XuGap.ActualAnchoredInnerChosenCount851.payloadCard
#print axioms XuGap.ActualAnchoredInnerChosenCount851.payloadSubset
#print axioms XuGap.ActualAnchoredInnerChosenCount851.anchorOwned
#print axioms XuGap.ActualAnchoredInnerChosenCount851.actualAnchoredChosenCountNativeSuperset
