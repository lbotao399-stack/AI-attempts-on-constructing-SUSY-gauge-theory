import B7ActualOldRareSeparateProfileOriginalIdentity432
import ActualOldInheritedChosenBasisProvenance432
import ActualOldLaterSelectedProvenanceDirectRead432

/-! Actual rare companion branch support, exact zero proof.
The original χrare profile amplitude has already multiplied
the chosen numbered oldE in the literal provenance. If one
of its designated representatives is below its true plateau
threshold, that entire numbered coefficient is zero for all
external subsets, and the original ordered provenance
convolution is zero. The positive event restriction therefore
does not alter or multiply the signed coefficient.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap XuGap.Sprint19
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualMicroscopicRowsU01 OriginalActualCompletePathMatrix948
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualOldChosenProvenanceZeroMember432(odd:Mark→Bool)
    (w:List (Finset Mark→Ext))(F:Finset Mark→Ext)(hF:F∈w)
    (hZero:∀J,F J=0)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (A:Basis)(bs:List (Basis×Basis)):
    actualOldInheritedChosenProvenance432 odd w I cs A bs=0:=by
  induction w generalizing I cs A bs with
  | nil=>simp at hF
  | cons G rest ih=>
    cases cs with
    | nil=>rfl
    | cons ij cs=>
      cases bs with
      | nil=>rfl
      | cons BC bs=>
        rcases List.mem_cons.mp hF with h|h
        · subst G
          simp [actualOldInheritedChosenProvenance432,hZero,actualOutputCoefficient]
        · simp [actualOldInheritedChosenProvenance432,ih h ij.2 cs BC.2 bs]

variable {I RR E K Optional G:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
local notation "Copy"=>Σe:E,Fin (mult (.inl e))
variable (roles:List Role)
variable (RRare:Finset Copy)
variable (RC:ActualOldRareSelectedRead432 A (O:=RRare))
variable (χrare:Link N.val→ℝ→ℝ)
variable (P:Prior)
variable (hRole:∀e∈RRare,(.inl e:Role)∈roles)
variable (threshold:ℝ)
variable (plateau:∀z:Used→ℝ,∀o:RRare,∀e∈RC.args o,
    actualOldOccupiedUsedNoiseRadius432 A z e<threshold→actualOldRareProfile432 A χrare z e=1)

/-- The event set is deduplicated by physical link ONLY
for the positive probability calculation; the original
prior still retains every numbered E and its amplitude. -/
def actualOldChosenPriorRareLive432(z:Used→ℝ):Prop:=
  ∀e∈actualOldRareChosenEventRoster432 RC,
    threshold≤actualOldOccupiedUsedNoiseRadius432 A z e

theorem actualOldChosenPriorRareZeroOutside432(odd:Mark→Bool)
    (z:Used→ℝ)(S:Finset Mark)(cs:List(Finset Mark×Finset Mark))
    (B:Basis)(bs:List(Basis×Basis))
    (notLive:¬actualOldChosenPriorRareLive432 A RRare RC threshold z):
    actualOldInheritedChosenProvenance432 odd
      (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult
        (actualOldPriorRareSelected432 A χrare RRare RC P z))) S cs B bs=0:=by
  classical
  unfold actualOldChosenPriorRareLive432 at notLive
  push_neg at notLive
  obtain ⟨e,he,hsmall⟩:=notLive
  obtain ⟨o,_,rfl⟩:=Finset.mem_image.mp he
  have hVan:=actualOldRareChosenVariantZero432 A RC χrare z o threshold (plateau z o) hsmall
  let F:=actualOldLaterPhysicalRoleEntry432 D SLog mult
    (actualOldPriorRareSelected432 A χrare RRare RC P z) (.inl o.val)
  have hF:F∈roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult
      (actualOldPriorRareSelected432 A χrare RRare RC P z)):=
    List.mem_map.mpr ⟨.inl o.val,hRole o.val o.property,rfl⟩
  have hZero:∀J,F J=0:=by
    intro J
    change (actualOldPriorRareSelected432 A χrare RRare RC P z).oldE o.val J=0
    rw [actualOldPriorRareSelectedE432 A χrare RRare RC P z o.val J o.property,hVan]
    simp
  exact actualOldChosenProvenanceZeroMember432 odd _ F hF hZero S cs B bs

end
end Step17Source.Occupied.Marked
