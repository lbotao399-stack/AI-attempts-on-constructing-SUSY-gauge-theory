import ActualOriginalRHSRectangleLocalityJan02
import B7ActualOldRHSXiLocalRectangleReadRelation432

/-! Actual cross-outer local physical repair decoder. The local
cell-roster determination and width cap are proved from literal
five-pass geometry in the companion note; native replay pending.
Complete color/mark queries on the explicit local radius, original
positive proper-color spacing and same raw/frame closure imply the
existing physical repair equality. No independently supplied
lowest-color cell net or local repair instruction. -/
namespace Step17Source.Occupied.OriginalRHSCrossOuterLocalityJan02
open Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "Rect"=>ActualOldRHSRectangle432 n
local notation "Psite"=>XuGap.ActualFiniteSU2OverlapU01.Site n
local notation "Link"=>XuGap.ActualFiniteSU2OverlapU01.Link n
local notation "SU2"=>XuGap.ActualFiniteSU2OverlapU01.SU2
variable (H C0:ℕ)(χ χ':Site n→ℕ)(rank:Finset ℕ→ℕ)
local notation "Cells1"=>actualOldRHSPhysicalCells432 H χ rank C0
local notation "Cells2"=>actualOldRHSPhysicalCells432 H χ' rank C0
local notation "C"=>↥Cells1
local notation "D"=>↥Cells2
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

variable (allColors:Finset ℕ)
def centerDeterminationRadius :ℕ:=(1001*allColors.card+24)*H
def repairDeterminationRadius :ℕ:=centerDeterminationRadius H allColors+4*H+1

/-- Actual safe finite site-color/mark query centers for one requested
physical link. The full raw and color-mark product query is not
replaced by only its center or by an independent record. -/
def determiningSites (e:Link):Finset (Site n):=
  actualSiteBall (repairDeterminationRadius H allColors) (actualOldRHSPhysicalSite432 e.1)

variable (Q:Finset Link)
def completeDeterminingSites:Finset (Site n):=
  Q.biUnion (determiningSites H allColors)

variable (hWindowsColor:∀x∈completeDeterminingSites H allColors Q,χ x=χ' x)
variable (hWindowsMark:∀x∈completeDeterminingSites H allColors Q,m x=m' x)
/-- The original complete greedy/subdivision theorem proved in the
companion note at radius (1001*K+24)H, with positive source H,C0
width bound. Keep the actual roster equality, not independent
rectangle choices. -/
variable (hCellLocal:∀x P,x∈actualOldRHSRectSites432 P→
  colorAgree χ χ' x (centerDeterminationRadius H allColors)→
  (P∈Cells1↔P∈Cells2))
variable (hWidth:∀P:C,∀i,P.val.width i≤4*H)
variable (hProper:∀x y, x≠y→nativeSupDist x y≤1000*H→χ x≠χ y)

theorem colorAgreementAtLink (e:Link)(he:e∈Q):
    colorAgree χ χ' (actualOldRHSPhysicalSite432 e.1) (repairDeterminationRadius H allColors):=
  fun x hx=>hWindowsColor x (Finset.mem_biUnion.mpr
    ⟨e,he,distInBall _ _ _ hx⟩)

theorem actualOwnerAppears (e:Link)
    (he:actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q):
    (X1.owns e).val∈Cells2 := by
  have hQ:e∈Q:=he (X1.ownedMem e)
  have hsite:actualOldRHSPhysicalSite432 e.1∈actualOldRHSRectSites432 (X1.owns e).val:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (X1.ownedMem e)).2.1⟩
  apply (hCellLocal _ _ hsite ?_).mp (X1.owns e).property
  intro y hy
  apply colorAgreementAtLink H χ χ' allColors Q hWindowsColor e hQ y
  exact hy.trans (by unfold repairDeterminationRadius;omega)

theorem actualCellColorAndMark (c:C)(hQ:actualOldRHSPhysicalClosure432 c.val⊆Q)
    (hc:(actualOldRHSPhysicalClosure432 c.val).Nonempty):
    ∀x∈actualOldRHSRectSites432 c.val,χ x=χ' x∧m x=m' x := by
  obtain ⟨e,he⟩:=hc
  have hsite:actualOldRHSPhysicalSite432 e.1∈actualOldRHSRectSites432 c.val:=by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  intro x hx
  have hd:=rectSiteDiameter c.val (4*H) (hWidth c)
    (actualOldRHSPhysicalSite432 e.1) x hsite hx
  have hq:x∈completeDeterminingSites H allColors Q:=Finset.mem_biUnion.mpr
    ⟨e,hQ he,distInBall _ _ _ (hd.trans (by unfold repairDeterminationRadius;omega))⟩
  exact ⟨hWindowsColor x hq,hWindowsMark x hq⟩

theorem actualCellMinUnique (c:C)
    (x:Site n)(hx:x∈actualOldRHSRectSites432 c.val)
    (hm:χ x=actualOldRHSLowestSiteColor432 H C0 χ rank hSites c):
    x=actualOldRHSLowestColorSite432 H C0 χ rank hSites c := by
  classical
  let y:=actualOldRHSLowestColorSite432 H C0 χ rank hSites c
  have hy:=Classical.choose_spec (show ∃z∈actualOldRHSRectSites432 c.val,
    χ z=actualOldRHSLowestSiteColor432 H C0 χ rank hSites c from
      Finset.exists_mem_eq_inf' (hSites c) χ)
  by_contra hne
  apply hProper x y hne
  · exact (rectSiteDiameter c.val (4*H) (hWidth c) x y hx hy.1).trans (by omega)
  · exact hm.trans hy.2.symm

/-- Reentry to the exact original cross-completion decoder; its
local cell/rank/net receipts are now provided by the explicit
original color/mark query geometry and positive proper spacing. -/
theorem actualCrossOuterRepairedRead (U V:XuGap.ActualFiniteSU2OverlapU01.Config n)
    (gf gf':Psite→SU2)(a:ℝ)(R:ℕ→ℝ)
    (hRaw:∀e∈Q,U e=V e)
    (hFrame:∀e∈Q,gf e.1=gf' e.1∧
      gf (XuGap.ActualFiniteSU2OverlapU01.advance e.1 e.2)=
      gf' (XuGap.ActualFiniteSU2OverlapU01.advance e.1 e.2))
    (e:Link)(he:actualOldRHSPhysicalClosure432 (X1.owns e).val⊆Q):
    actualOldRHSRepairRecordValue432 U gf a R RF e=
      actualOldRHSRepairRecordValue432 V gf' a R RF' e :=
  actualOldRHSLocalDecodedPhysicalReferenceEq432 H C0 χ χ' rank h h' m m'
    hSites hSites' referenceNet charge Q
    (actualOwnerAppears H C0 χ χ' rank h allColors Q hWindowsColor hCellLocal)
    (fun c hQ hc x hx=>(actualCellColorAndMark H C0 χ χ' rank m m' allColors Q
      hWindowsColor hWindowsMark hWidth c hQ hc x hx).1)
    (fun c hQ hc x hx=>(actualCellColorAndMark H C0 χ χ' rank m m' allColors Q
      hWindowsColor hWindowsMark hWidth c hQ hc x hx).2)
    (fun c _ _ x hx hm=>actualCellMinUnique H C0 χ rank hSites hWidth hProper c x hx hm)
    U V gf gf' hRaw hFrame a R e he

end
end Step17Source.Occupied.OriginalRHSCrossOuterLocalityJan02
