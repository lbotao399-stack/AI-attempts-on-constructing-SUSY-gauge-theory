import ActualIntrinsicReferencePotentialRegionGrammarJan02
import ActualIntrinsicRegionGeneratedDegreeBoundsJan02
import ActualExplicitIntrinsicRegionWordJan02

/-! Exact structural word inclusion into the finite reference
potential carrier. Actual local selected path embeddings
and actual generated degree receipts are consumed, not
numeric weights from an inert field. No global witness. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {F Read Seed:Type}[Fintype F][DecidableEq F][LinearOrder F][DecidableEq Seed]
variable {A B:PathMatrix F F}
variable (PS PG:F→F→Type)
variable (sKeep:∀i j,Finset (PS i j))(gKeep:∀i j,Finset (PG i j))
variable (smap:∀i j,A.Path i j→PS i j)(gmap:∀i j,B.Path i j→PG i j)
variable (hs:∀i j p,smap i j p∈sKeep i j)(hg:∀i j p,gmap i j p∈gKeep i j)
local notation "Sqs"=>actualIntrinsicRefBareQuadsJan02 PS sKeep
local notation "Gqs"=>actualIntrinsicRefNumberQuadsJan02 PG gKeep
variable (ad bare tail:ℕ)

theorem actualIntrinsicBareQuadPotentialMemJan02(p:ActualOldSameBareQuadPath432 A):
    actualIntrinsicBareQuadJan02 PS smap p∈Sqs:=by
  apply actualIntrinsicRefBareQuadMemJan02
  exact hs _ _ _

theorem actualIntrinsicNumberQuadPotentialMemJan02(p:ActualOldNumberQuadPath432 B):
    actualIntrinsicNumberQuadJan02 PG gmap p∈Gqs:=by
  apply actualIntrinsicRefNumberQuadMemJan02
  exact hg _ _ _

theorem actualIntrinsicBareAdPotentialMemJan02(p:ActualOldSameBareAdExpPath432 A)
    (h:p.degree≤ad):
    actualIntrinsicBareAdJan02 PS smap p∈actualIntrinsicRefAdsJan02 (F:=F) Sqs ad:=by
  apply actualIntrinsicRefAdsMemJan02
  · simpa [actualIntrinsicBareAdJan02] using Nat.succ_le_succ h
  · simpa [actualIntrinsicBareAdJan02] using h
  · intro x hx
    unfold actualIntrinsicBareAdJan02 at hx
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
    rw [←hi]
    exact actualIntrinsicBareQuadPotentialMemJan02 PS sKeep smap hs (p.steps i).quad

theorem actualIntrinsicNumberAdPotentialMemJan02(p:ActualOldNumberAdExpPath432 B)
    (h:p.degree≤ad):
    actualIntrinsicNumberAdJan02 PG gmap p∈actualIntrinsicRefAdsJan02 (F:=F) Gqs ad:=by
  apply actualIntrinsicRefAdsMemJan02
  · simpa [actualIntrinsicNumberAdJan02] using Nat.succ_le_succ h
  · simpa [actualIntrinsicNumberAdJan02] using h
  · intro x hx
    unfold actualIntrinsicNumberAdJan02 at hx
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
    rw [←hi]
    exact actualIntrinsicNumberQuadPotentialMemJan02 PG gKeep gmap hg (p.steps i).quad

theorem actualIntrinsicBareDuhamelPotentialMemJan02(p:ActualOldSameBareDuhamelPath432 A)
    (hL:p.adL.degree≤ad)(hR:p.adR.degree≤ad):
    actualIntrinsicBareDuhamelJan02 PS smap p∈actualIntrinsicRefDuhamelJan02 (F:=F) Sqs ad:=by
  exact actualIntrinsicRefDuhamelMemJan02 _ _ _
    (actualIntrinsicBareQuadPotentialMemJan02 PS sKeep smap hs p.delta)
    (actualIntrinsicBareAdPotentialMemJan02 PS sKeep smap hs ad p.adL hL)
    (actualIntrinsicBareAdPotentialMemJan02 PS sKeep smap hs ad p.adR hR)

theorem actualIntrinsicNumberDuhamelPotentialMemJan02(p:ActualOldNumberDuhamelPath432 B)
    (hL:p.adL.degree≤ad)(hR:p.adR.degree≤ad):
    actualIntrinsicNumberDuhamelJan02 PG gmap p∈actualIntrinsicRefDuhamelJan02 (F:=F) Gqs ad:=by
  exact actualIntrinsicRefDuhamelMemJan02 _ _ _
    (actualIntrinsicNumberQuadPotentialMemJan02 PG gKeep gmap hg p.delta)
    (actualIntrinsicNumberAdPotentialMemJan02 PG gKeep gmap hg ad p.adL hL)
    (actualIntrinsicNumberAdPotentialMemJan02 PG gKeep gmap hg ad p.adR hR)

-- Actual original newest finite sign bank of the region.
variable (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
variable (sr:∀i j,R.newest.Path i j→PS i j)
variable (hr:∀i j p,sr i j p∈sKeep i j)
variable (owner:Finset Seed)(p:ActualOldDressedRegionChoice432 R J B)
variable (hBare:(R.terms.get p.rotationIndex).length≤bare∧
  ∀q∈R.terms.get p.rotationIndex,q.adL.degree≤ad∧q.adR.degree≤ad)
variable (hConjugation:∀i,(p.conjugation i).2.degree≤ad)
variable (hTail:p.numberTail.length≤tail∧
  ∀q∈p.numberTail,q.adL.degree≤ad∧q.adR.degree≤ad)
local notation "w"=>actualIntrinsicDressedRegionWordJan02 PS PG R J sr gmap owner p

/-- Actual complete selected region word enters the fixed
static finite reference grammar once its literal original
generated degree and path membership receipts are supplied.
The original actual raw Duhamel length is twice the bare
word length, so conjugation has at most 2*bare slots. -/
theorem actualIntrinsicDressedRegionPotentialMemJan02:
    w∈actualIntrinsicReferencePotentialRegionWordsJan02 PS PG sKeep gKeep ad bare tail owner:=by
  have hC:(actualOldRotationChosenReadWord432 R J p.rotationIndex).term.2.length=
      2*(R.terms.get p.rotationIndex).length:=by
    simp [actualOldRotationChosenReadWord432,actualOldSameBareDuhamelTerm432,
      List.length_flatMap,List.sum_replicate]
  apply actualIntrinsicReferencePotentialRegionMemJan02
  · simpa [actualIntrinsicDressedRegionWordJan02] using hBare.1
  · simp only [actualIntrinsicDressedRegionWordJan02,List.length_ofFn]
    rw [hC]
    exact Nat.mul_le_mul_left 2 hBare.1
  · simpa [actualIntrinsicDressedRegionWordJan02] using hTail.1
  · intro q hq
    unfold actualIntrinsicDressedRegionWordJan02 at hq
    obtain ⟨r,hm,rfl⟩:=List.mem_map.mp hq
    exact actualIntrinsicBareDuhamelPotentialMemJan02 PS sKeep sr hr ad r
      (hBare.2 r hm).1 (hBare.2 r hm).2
  · intro q hq
    unfold actualIntrinsicDressedRegionWordJan02 at hq
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hq
    rw [←hi]
    exact actualIntrinsicNumberAdPotentialMemJan02 PG gKeep gmap hg ad _ (hConjugation i)
  · intro q hq
    unfold actualIntrinsicDressedRegionWordJan02 at hq
    obtain ⟨r,hm,rfl⟩:=List.mem_map.mp hq
    exact actualIntrinsicNumberDuhamelPotentialMemJan02 PG gKeep gmap hg ad r
      (hTail.2 r hm).1 (hTail.2 r hm).2

end
end Step17Source.Occupied.Marked
