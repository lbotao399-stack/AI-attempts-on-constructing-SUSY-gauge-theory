import B7ActualOldRHSXiPhysicalCellDecoder432
import B7ActualOldCrossRHSRepairRecordPhysicalRead432

/-! Literal local relation for two independently completed actual
RHS ξ decoded rectangle rosters. Actual common physical rectangle
identity gives closure/rank; genuine local roster preservation and
unique midpoint identify every owner in that closure; exact
lowest-color mark and fixed reference net give the SAME ordered
candidate functions. No arbitrary global decoded equality.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualFiniteSU2OverlapU01 (coord advance)
open XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : NeZero (2*n):=⟨by positivity⟩
local notation "Rect"=>ActualOldRHSRectangle432 n
local notation "Psite"=>XuGap.ActualFiniteSU2OverlapU01.Site n
local notation "Link"=>XuGap.ActualFiniteSU2OverlapU01.Link n
local notation "SU2"=>XuGap.ActualFiniteSU2OverlapU01.SU2
variable (H C0:ℕ)(χ χ':Site n→ℕ)(rank:Finset ℕ→ℕ)
local notation "Cells1"=>actualOldRHSPhysicalCells432 H χ rank C0
local notation "Cells2"=>actualOldRHSPhysicalCells432 H χ' rank C0
local notation "C"=> ↥Cells1
local notation "D"=> ↥Cells2
variable (h:ActualOldRHSCellGeometryReceipt432 H C0 χ rank)
variable (h':ActualOldRHSCellGeometryReceipt432 H C0 χ' rank)
local notation "X1"=>actualOldRHSPhysicalCellComplex432 H C0 χ rank h
local notation "X2"=>actualOldRHSPhysicalCellComplex432 H C0 χ' rank h'
variable (m m':Site n→PhysicalSignedTagGroup)
variable (hSites:∀P:C,(actualOldRHSRectSites432 P.val).Nonempty)
variable (hSites':∀P:D,(actualOldRHSRectSites432 P.val).Nonempty)
variable (referenceNet:(Fin 4→ℕ)→List (Index→SU2))
variable (charge:PhysicalSignedTagGroup→SU2→SU2)
local notation "RF"=>actualOldRHSDecodedInstruction432 H C0 χ rank h m hSites referenceNet charge
local notation "RF'"=>actualOldRHSDecodedInstruction432 H C0 χ' rank h' m' hSites' referenceNet charge
variable (Q:Finset Link)

/-- Genuine original geometry locality on the complete query
region, established by the finite color-rank center/width and
five-step subdivision decoder. Every actual retained lower
owner rectangle appears literally in the other roster.
The original unique lowest site (proper-color spacing) and
complete local mark/color agreement are actual receipts. -/
variable (hLocalCells:∀e:Link,actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q→(X1.owns e).val∈Cells2)
variable (hColor:∀c:C,actualOldRHSPhysicalClosure432 c.val⊆Q→(actualOldRHSPhysicalClosure432 c.val).Nonempty→
  ∀x∈actualOldRHSRectSites432 c.val,χ x=χ' x)
variable (hMark:∀c:C,actualOldRHSPhysicalClosure432 c.val⊆Q→(actualOldRHSPhysicalClosure432 c.val).Nonempty→
  ∀x∈actualOldRHSRectSites432 c.val,m x=m' x)
variable (hMinUnique:∀c:C,actualOldRHSPhysicalClosure432 c.val⊆Q→(actualOldRHSPhysicalClosure432 c.val).Nonempty→
    ∀x∈actualOldRHSRectSites432 c.val,
      χ x=actualOldRHSLowestSiteColor432 H C0 χ rank hSites c→
      x=actualOldRHSLowestColorSite432 H C0 χ rank hSites c)

def actualOldRHSLocalRectangleRelation432(c:C)(d:D):Prop:=
  c.val=d.val∧actualOldRHSPhysicalClosure432 c.val⊆Q∧(actualOldRHSPhysicalClosure432 c.val).Nonempty

theorem actualOldRHSLocalOwnerRectangleEq432(e:Link)
    (he:actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q):
    (X1.owns e).val=(X2.owns e).val:=by
  classical
  let d:D:=⟨(X1.owns e).val,hLocalCells e he⟩
  have hc:actualOldRHSRectRelativeInside432 d.val (actualOldRHSPhysicalLinkMid432 e):=
    Classical.choose_spec (ExistsUnique.exists (h.mid e))
  have hd:d=X2.owns e:=ExistsUnique.unique (h'.mid e) hc
    (Classical.choose_spec (ExistsUnique.exists (h'.mid e)))
  exact congrArg Subtype.val hd

theorem actualOldRHSLocalRectangleOwners432(c:C)(d:D)
    (hr:actualOldRHSLocalRectangleRelation432 H C0 χ χ' rank Q c d)
    (e:Link)(he:e∈actualOldRHSPhysicalClosure432 c.val):
    actualOldRHSLocalRectangleRelation432 H C0 χ χ' rank Q (X1.owns e) (X2.owns e):=by
  have hq:actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q:=
    (X1.lowerClosure c e he).trans hr.2.1
  exact ⟨actualOldRHSLocalOwnerRectangleEq432 H C0 χ χ' rank h h' Q hLocalCells e hq,hq,⟨e,X1.ownedMem e⟩⟩

/-- Exact actual same smallest colour and its unique site on
a common rectangle, then the same physical signed/charge mark.
No assumption of numerically identical frames outside it. -/
theorem actualOldRHSLocalCellSymmetryEq432(c:C)(d:D)
    (hr:actualOldRHSLocalRectangleRelation432 H C0 χ χ' rank Q c d):
    actualOldRHSCellSymmetry432 H C0 χ rank m hSites c=
      actualOldRHSCellSymmetry432 H C0 χ' rank m' hSites' d:=by
  classical
  have hc:=Classical.choose_spec (show ∃x∈actualOldRHSRectSites432 c.val,χ x=
    actualOldRHSLowestSiteColor432 H C0 χ rank hSites c from Finset.exists_mem_eq_inf' (hSites c) χ)
  have hd:=Classical.choose_spec (show ∃x∈actualOldRHSRectSites432 d.val,χ' x=
    actualOldRHSLowestSiteColor432 H C0 χ' rank hSites' d from Finset.exists_mem_eq_inf' (hSites' d) χ')
  have hmin:actualOldRHSLowestSiteColor432 H C0 χ rank hSites c=
      actualOldRHSLowestSiteColor432 H C0 χ' rank hSites' d:=by
    unfold actualOldRHSLowestSiteColor432
    apply le_antisymm
    · rw [←hd.2,←hColor c hr.2.1 hr.2.2 _ (hr.1.symm ▸ hd.1)]
      exact Finset.inf'_le _ (hr.1.symm ▸ hd.1)
    · rw [←hc.2,hColor c hr.2.1 hr.2.2 _ hc.1]
      exact Finset.inf'_le _ (hr.1 ▸ hc.1)
  have hx:actualOldRHSLowestColorSite432 H C0 χ' rank hSites' d=
      actualOldRHSLowestColorSite432 H C0 χ rank hSites c:=by
    apply hMinUnique c hr.2.1 hr.2.2
    · exact hr.1.symm ▸ hd.1
    · rw [hColor c hr.2.1 hr.2.2 _ (hr.1.symm ▸ hd.1),hd.2,←hmin]
  unfold actualOldRHSCellSymmetry432
  rw [hx,hMark c hr.2.1 hr.2.2 _ hc.1]

theorem actualOldRHSLocalCellNetEq432(c:C)(d:D)
    (hr:actualOldRHSLocalRectangleRelation432 H C0 χ χ' rank Q c d):
    actualOldRHSCellNet432 H C0 χ rank m hSites referenceNet charge c=
      actualOldRHSCellNet432 H C0 χ' rank m' hSites' referenceNet charge d:=by
  unfold actualOldRHSCellNet432
  rw [actualOldRHSLocalCellSymmetryEq432 H C0 χ χ' rank m m' hSites hSites'
    Q hColor hMark hMinUnique c d hr,hr.1]

open XuGap.ActualRepairedGaugeFrame851
local notation "CC"=>actualExtendedRepairCellComplex432 X1
local notation "DD"=>actualExtendedRepairCellComplex432 X2
local notation "Rank1"=>actualExtendedRepairRank432 RF.rank
local notation "Rank2"=>actualExtendedRepairRank432 RF'.rank
local notation "Net1"=>actualExtendedRepairNet432 RF.net
local notation "Net2"=>actualExtendedRepairNet432 RF'.net
local notation "EC"=>C⊕(Psite×Fin 4)
local notation "ED"=>D⊕(Psite×Fin 4)

def actualOldRHSLocalExtendedRelation432:EC→ED→Prop
  | .inl c,.inl d=>actualOldRHSLocalRectangleRelation432 H C0 χ χ' rank Q c d
  | _,_=>False

variable (U V:XuGap.ActualFiniteSU2OverlapU01.Config n)(gf gf':Psite→SU2)
variable (hRaw:∀e∈Q,U e=V e)
variable (hFrame:∀e∈Q,gf e.1=gf' e.1∧gf (advance e.1 e.2)=gf' (advance e.1 e.2))

/-- All actual geometry-relation fields supplied by true same
local rectangles and their literal decoder. Virtual rank5
never appears in the relation or as a physical owner. -/
def actualOldRHSLocalDecodedCrossRepairGeometry432:
    ActualOldCrossRepairGeometry432 CC DD (gaugeFrame gf U) (gaugeFrame gf' V)
      Rank1 Rank2 Net1 Net2 (actualOldRHSLocalExtendedRelation432 H C0 χ χ' rank Q) where
  closure c d hr:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    exact congrArg actualOldRHSPhysicalClosure432 hr.1
  rank c d hr:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    exact congrArg actualOldRHSRectRank432 hr.1
  boundary c d hr e he:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    have hOwner:=(actualOldRHSLocalRectangleOwners432 H C0 χ χ' rank h h' Q hLocalCells c d hr e he).1
    change (Sum.inl (X1.owns e):EC)=Sum.inl c↔(Sum.inl (X2.owns e):ED)=Sum.inl d
    simp only [Sum.inl.injEq,Subtype.ext_iff]
    rw [hOwner,hr.1]
  owners c d hr e he:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    exact actualOldRHSLocalRectangleOwners432 H C0 χ χ' rank h h' Q hLocalCells c d hr e he
  candidates c d hr:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    have hn:=actualOldRHSLocalCellNetEq432 H C0 χ χ' rank m m' hSites hSites'
      referenceNet charge Q hColor hMark hMinUnique c d hr
    change List.Forall₂ (actualOldCellFrameAgreement432 CC (.inl c))
      (actualOldRHSCellNet432 H C0 χ rank m hSites referenceNet charge c)
      (actualOldRHSCellNet432 H C0 χ' rank m' hSites' referenceNet charge d)
    rw [←hn]
    apply List.Forall₂.refl
    intro f x hx
    rfl
  raw c d hr e he:=by
    rcases c with c|c <;> rcases d with d|d <;> try contradiction
    have hq:e∈Q:=hr.2.1 he
    obtain ⟨hf1,hf2⟩:=hFrame e hq
    simp [gaugeFrame,hRaw e hq,hf1,hf2]

variable (a:ℝ)(R:ℕ→ℝ)
theorem actualOldRHSLocalDecodedPhysicalReferenceEq432(e:Link)
    (he:actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q):
    actualOldRHSRepairRecordValue432 U gf a R RF e=
      actualOldRHSRepairRecordValue432 V gf' a R RF' e:=by
  have hr:actualOldRHSLocalExtendedRelation432 H C0 χ χ' rank Q (CC.owns e) (DD.owns e):=
    ⟨actualOldRHSLocalOwnerRectangleEq432 H C0 χ χ' rank h h' Q hLocalCells e he,
       he,⟨e,X1.ownedMem e⟩⟩
  have hq:e∈Q:=he (X1.ownedMem e)
  obtain ⟨h1,h2⟩:=hFrame e hq
  exact actualOldCrossRHSRepairRecordReadEq432 RF RF' U V gf gf' a R
    (actualOldRHSLocalDecodedCrossRepairGeometry432 H C0 χ χ' rank h h' m m'
      hSites hSites' referenceNet charge Q hLocalCells hColor hMark hMinUnique U V gf gf' hRaw hFrame)
    e hr h1 h2

end
end Step17Source.Occupied.Marked
