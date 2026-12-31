import ActualOldSignedBoxOwnerMasks432
import OriginalActualVeryLargeSeedPrice851
import OriginalActualOwnerAnchorCount851

/-! Literal actual old signed H2 affected roster: existence of a genuine
very-large fine/noise input within specified physical native radius.
A chosen strongly tested physical source is in the same A; count its
affected coarse face labels by one true physical ball and six orientations.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (Xh:I)(L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)

def actualOldSignedAffectedFace432(Ac:Finset C)(D:ℕ)(T:ℝ):Finset C:=by
  classical
  exact Ac.filter fun q=>
    (∃p:F,T<chord (Xh.fineGroup p)∧
      nativeSupDist (actualOldSignedCoarseAnchor432 cutC h q.1)
        (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤D) ∨
    (∃b:B,T<chord (Xh.noiseGroup b)∧
      nativeSupDist (actualOldSignedCoarseAnchor432 cutC h q.1)
        (actualOldSignedCoarseAnchor432 cutC h b.1)≤D)

def actualOldSignedAffectedBall432(D:ℕ)(x:NativeSite M.val):Finset C:=
  Finset.univ.filter (fun q=>nativeSupDist
    (actualOldSignedCoarseAnchor432 cutC h q.1) x≤D)

theorem actualOldSignedAffectedBallCard432(D:ℕ)(x:NativeSite M.val):
    (actualOldSignedAffectedBall432 cutC h D x).card≤6*(2*D+1)^4:=by
  classical
  let A:=actualOldSignedAffectedBall432 cutC h D x
  let e:C→NativeSite M.val×HistTwo:=fun q=>
    (actualOldSignedCoarseAnchor432 cutC h q.1,q.2)
  have he:Function.Injective e:=by
    intro p q hh
    apply Prod.ext
    · exact (actualOldSignedNativeOrientedStartEquiv432 cutC h).injective
        (actualOldNativeSiteInjective432 (congrArg Prod.fst hh))
    · exact congrArg Prod.snd hh
  have hsub:A.image e⊆(actualSiteBall D x).product Finset.univ:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    have hd: nativeSupDist (actualOldSignedCoarseAnchor432 cutC h q.1) x≤D:=(Finset.mem_filter.mp hq).2
    rw [XuGap.ActualNativeOwnerFineCount851.nativeSupSymm] at hd
    exact Finset.mem_product.mpr ⟨distInBall D x _ hd,Finset.mem_univ _⟩
  rw [←Finset.card_image_of_injective A he]
  have h6:Fintype.card HistTwo=6:=by decide
  calc
    _≤((actualSiteBall D x).product (Finset.univ:Finset HistTwo)).card:=Finset.card_le_card hsub
    _≤_:=by simpa [Finset.card_product,h6,mul_comm] using Nat.mul_le_mul_right 6 (ballCard D x)

theorem actualOldSignedAffectedCount432(Af:Finset F)(Ab:Finset B)(Ac:Finset C)(D:ℕ)(T:ℝ)
    (hOwnF:∀q∈Ac,∀p:F,T<chord (Xh.fineGroup p)→
      nativeSupDist (actualOldSignedCoarseAnchor432 cutC h q.1)
        (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤D→p∈Af)
    (hOwnB:∀q∈Ac,∀b:B,T<chord (Xh.noiseGroup b)→
      nativeSupDist (actualOldSignedCoarseAnchor432 cutC h q.1)
        (actualOldSignedCoarseAnchor432 cutC h b.1)≤D→b∈Ab):
    (actualOldSignedAffectedFace432 Xh L cutF cutC h Ac D T).card≤
      (6*(2*D+1)^4)*((veryFine Xh Af T).card+(veryNoise Xh Ab T).card):=by
  classical
  let fb:=fun p:F=>actualOldSignedAffectedBall432 cutC h D
    (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)
  let nb:=fun b:B=>actualOldSignedAffectedBall432 cutC h D
    (actualOldSignedCoarseAnchor432 cutC h b.1)
  let Flarge:=veryFine Xh Af T
  let Blarge:=veryNoise Xh Ab T
  have hsub:actualOldSignedAffectedFace432 Xh L cutF cutC h Ac D T⊆
      Flarge.biUnion fb∪Blarge.biUnion nb:=by
    intro q hq
    obtain ⟨hq,hs⟩:=Finset.mem_filter.mp hq
    rcases hs with ⟨p,hp,hd⟩|⟨b,hb,hd⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨hOwnF q hq p hp hd,hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,
        Finset.mem_filter.mpr ⟨hOwnB q hq b hb hd,hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
  have hf:(Flarge.biUnion fb).card≤(6*(2*D+1)^4)*Flarge.card:=by
    apply Finset.card_biUnion_le.trans
    simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum
      (s:=Flarge) (fun p _=>actualOldSignedAffectedBallCard432 cutC h D _)
  have hb:(Blarge.biUnion nb).card≤(6*(2*D+1)^4)*Blarge.card:=by
    apply Finset.card_biUnion_le.trans
    simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum
      (s:=Blarge) (fun b _=>actualOldSignedAffectedBallCard432 cutC h D _)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le.trans (by omega))

end
end Step17Source.Occupied.Marked
