import OriginalActualChosenSeedSector851
import OriginalActualInnerOwnerRefinement851
import Mathlib.Data.Finset.Sum

/-! The actual selected typed seed roster in ONE original inner component.
The image retains the original fine/noise/flag tags exactly, without
counting any incident sites or signed-channel copies as seeds. Native
chosen profiles pay this roster via the old physical threshold count.
Source-only receiver; actual physical profile and anchor hypotheses stay
explicit until registered on structural assignment support. -/
namespace XuGap.ActualChosenSeedSector851
open NativeSchwartz ActualSeedOwnerCardinality851 ActualInnerOwnerRefinement851
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualNativeOwnerSeedCount851 ActualCompleteFineReserve851 ActualLocalOwnerRawSeed851
open scoped BigOperators
noncomputable section
variable {Y F B C K Flag:Type}[PseudoMetricSpace Y][Fintype Y]
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
variable (sites:actualChosenSeeds Sf Sn Bad→Finset Y)(r:ℝ)(A:ActualInnerComponent sites r)

def actualInnerChosenImage432:Finset (F⊕(B⊕Flag)):=
  (actualInnerSeeds sites r A).image Subtype.val

theorem actualInnerChosenImageCard432:
    (actualInnerChosenImage432 Sf Sn Bad sites r A).card=(actualInnerSeeds sites r A).card:=by
  unfold actualInnerChosenImage432
  exact Finset.card_image_of_injective _ Subtype.val_injective

theorem actualInnerChosenImageSubset432:
    actualInnerChosenImage432 Sf Sn Bad sites r A⊆actualChosenSeeds Sf Sn Bad:=by
  intro x hx
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
  exact a.property

theorem actualInnerChosenTypedParts432:
    let E:=actualInnerChosenImage432 Sf Sn Bad sites r A
    E.toLeft⊆Sf ∧ E.toRight.toLeft⊆Sn ∧ E.toRight.toRight⊆Bad :=by
  have hs:actualInnerChosenImage432 Sf Sn Bad sites r A⊆Sf.disjSum (Sn.disjSum Bad):=
    actualInnerChosenImageSubset432 Sf Sn Bad sites r A
  have h:=Finset.subset_disjSum.mp hs
  have h' := Finset.subset_disjSum.mp h.2
  exact ⟨h.1,h'.1,h'.2⟩

theorem actualInnerChosenTypedCard432:
    let E:=actualInnerChosenImage432 Sf Sn Bad sites r A
    (actualChosenSeeds E.toLeft E.toRight.toLeft E.toRight.toRight).card=
      (actualInnerSeeds sites r A).card:=by
  let E:=actualInnerChosenImage432 Sf Sn Bad sites r A
  change (actualChosenSeeds E.toLeft E.toRight.toLeft E.toRight.toRight).card=_
  have he:actualChosenSeeds E.toLeft E.toRight.toLeft E.toRight.toRight=E:=by
    unfold actualChosenSeeds
    rw [Finset.toLeft_disjSum_toRight,Finset.toLeft_disjSum_toRight]
  rw [he]
  exact actualInnerChosenImageCard432 Sf Sn Bad sites r A

theorem actualInnerChosenCountNative432 (Af:Finset F)(Ab:Finset B)
    (χ:ℝ→ℝ)(δ W:ℝ)(hδ:0<δ)(hW:0<W)(ht:0<X.t)
    (hχ:∀ z,0≤z→z≤1→χ z=1)
    (hf:∀ p∈Sf,largeProfile χ (δ*X.t) (chord (X.fineGroup p))≠0)
    (hn:∀ b∈Sn,largeProfile χ (W*X.t) (chord (X.noiseGroup b))≠0)
    (hAf:(actualInnerChosenImage432 Sf Sn Bad sites r A).toLeft⊆Af)
    (hAb:(actualInnerChosenImage432 Sf Sn Bad sites r A).toRight.toLeft⊆Ab):
    (actualInnerSeeds sites r A).card≤
      actualN X Af Ab (actualInnerChosenImage432 Sf Sn Bad sites r A).toRight.toRight δ W:=by
  let E:=actualInnerChosenImage432 Sf Sn Bad sites r A
  obtain ⟨hF,hB,_⟩:=actualInnerChosenTypedParts432 Sf Sn Bad sites r A
  rw [←actualInnerChosenTypedCard432 Sf Sn Bad sites r A]
  exact actualSeedCountFromChosenProfiles X E.toLeft Af E.toRight.toLeft Ab E.toRight.toRight
    χ δ W hδ hW ht hAf hAb hχ
    (fun p hp=>hf p (hF hp)) (fun b hb=>hn b (hB hb))

end
end XuGap.ActualChosenSeedSector851
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenImageCard432
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenImageSubset432
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenTypedParts432
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenTypedCard432
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenCountNative432
