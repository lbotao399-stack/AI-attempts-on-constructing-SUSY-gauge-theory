import ActualOldSharpFinalKMarkedDerivativeRoster432
import ActualOldE1CloverActualPositiveLeafRebind432

/-! Actual comparative sharp marker count within a true
final merged K owner. Distinct physical η-failed positive
faces are charged once to a true flagged corner in the
same member owner; six sorted planes × four actual
corners. No volume or independent tag/draw multiplicity.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

def actualOldFinalKMergedFlags432(i:K):Finset D.flags:=
  (Finset.univ:Finset {x:Site n // x∈D.flags}).filter fun x=>
    restoredOwner D.halo actualOldPlaquetteCorners432 D.mult (.inl x)∈R.members i

abbrev ActualOldPositiveFaceAxes432:Type:=
  {a:Fin 4×Fin 4 // a.1<a.2}

theorem actualOldPositiveFaceAxesCard432:
    Fintype.card ActualOldPositiveFaceAxes432=6:=by decide

/-- One actual positive sorted face, given its actual
flagged corner, plane and corner role. All four stored
locations retained; retreat precedes inverse read. -/
def actualOldPositiveFaceAtCorner432
    (f:Site n)(a:ActualOldPositiveFaceAxes432)(c:Fin 4):OldPlaquetteIndex n:=
  let ρ:=a.val.1
  let σ:=a.val.2
  let x:=![f,retreat f ρ,retreat f σ,retreat (retreat f ρ) σ] c
  (x,ρ,σ)

theorem actualOldPositiveFaceCornerCover432
    (p:OldPlaquetteIndex n)(hp:p.2.1<p.2.2)
    (f:Site n)(hf:f∈actualOldPlaquetteCorners432 p):
    ∃c:Fin 4,actualOldPositiveFaceAtCorner432 f ⟨p.2,hp⟩ c=p:=by
  rcases p with ⟨x,ρ,σ⟩
  simp [actualOldPlaquetteCorners432] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,by simp [actualOldPositiveFaceAtCorner432,actualOldRetreatAdvance432]⟩
  · exact ⟨2,by simp [actualOldPositiveFaceAtCorner432,actualOldRetreatAdvance432]⟩
  · exact ⟨3,by simp [actualOldPositiveFaceAtCorner432,actualOldRetreatAdvance432,
      actualOldAdvanceCommute432,actualOldRetreatCommute432,actualOldAdvanceRetreatCommute432]⟩

/-- True physical marked face subset of existing merged
collar roster. Only η-failed p can contribute sharp
derivative, no other tagged correction occurrence. -/
def actualOldSharpFinalKMarkedFaces432(η:ℝ)(U:Config n)(i:K):Finset (OldPlaquetteIndex n):=
  (actualOldMergedKCollarRoster432 D (R.members i)).filter fun p=>
    p∈actualOldStartupFailed432 η U

theorem actualOldSharpFinalKMarkedFaceCard432
    (η:ℝ)(U:Config n)(i:K):
    (actualOldSharpFinalKMarkedFaces432 D R η U i).card≤
      24*(actualOldFinalKMergedFlags432 D R i).card:=by
  classical
  let A:=ActualOldPositiveFaceAxes432
  let F:=actualOldFinalKMergedFlags432 D R i
  let keys:=F.product ((Finset.univ:Finset A).product (Finset.univ:Finset (Fin 4)))
  let f: D.flags×A×Fin 4→OldPlaquetteIndex n:=
    fun d=>actualOldPositiveFaceAtCorner432 d.1.val d.2.1 d.2.2
  have hCover:actualOldSharpFinalKMarkedFaces432 D R η U i⊆keys.image f:=by
    intro p hp
    have hh:=Finset.mem_filter.mp hp
    obtain ⟨B,hB,hpB⟩:=(actualOldMergedKCollarMem432 D _ p).mp hh.1
    obtain ⟨htouch,hOwn⟩:=(actualOldOwnedCollarRoster_mem432 D B p).mp hpB
    obtain ⟨x,hx⟩:=Finset.not_disjoint_iff_nonempty_inter.mp htouch.2
    obtain ⟨hxF,hxP⟩:=Finset.mem_inter.mp hx
    let xF:D.flags:=⟨x,hxF⟩
    have hOwner:D.owner432 p htouch∈R.members i:=
      (actualOldMergedKCollarOwned432 D _ p htouch).mp hh.1
    have he:=D.ownerContainsTouchedFlag432 p htouch xF hxP
    have hMember:xF∈F:=by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,he ▸ hOwner⟩
    obtain ⟨c,hc⟩:=actualOldPositiveFaceCornerCover432 p htouch.1 x hxP
    exact Finset.mem_image.mpr ⟨(xF,⟨p.2,htouch.1⟩,c),
      Finset.mem_product.mpr ⟨hMember,Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩,hc⟩
  refine (Finset.card_le_card hCover).trans (Finset.card_image_le.trans ?_)
  simp [keys,A,F,Finset.card_product,actualOldPositiveFaceAxesCard432]
  omega

end
end Step17Source.Occupied.Marked
