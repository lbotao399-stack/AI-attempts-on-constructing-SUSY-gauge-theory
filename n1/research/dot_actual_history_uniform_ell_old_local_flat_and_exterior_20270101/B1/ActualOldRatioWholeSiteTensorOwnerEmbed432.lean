import ActualOldWholeSiteTensorRelabelAdmitted432
import ActualOldRatioLiteralKeyCompleteReadMove432

/-! Literal original whole-site tensor gate for a ratio unit
insertion: the same tensor leg roster and undirected geometry,
only owner keys are embedded into enlarged original selected gas.
Eligibility must use the same actual old physical predicate on
image owners; extra unit cannot own a tensor leg. No claim that
the original base/remote predicate follows from read equality.
Source only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {n m:ℕ}{Leg Old New OPath PPath Read:Type}
  [Fintype Leg][DecidableEq Leg]
variable (R:ActualOldWholeSiteTensorRecord432 n m Leg Old OPath PPath Read)
variable (e:Old↪New)
variable (guard:New→List Read)(eligible:New→Prop)
variable (hg:∀v,guard(e v)=R.guardReads v)
variable (he:∀v,eligible(e v)↔R.actualEligible v)

def actualOldRatioWholeSiteTensorOwnerEmbed432:
    ActualOldWholeSiteTensorRecord432 n m Leg New OPath PPath Read where
  slot:=R.slot
  owner:=e∘R.owner
  deco:=R.deco
  ownReads:=R.ownReads
  guardReads:=guard
  actualEligible:=eligible

local notation "R'"=>actualOldRatioWholeSiteTensorOwnerEmbed432 R e guard eligible

theorem actualOldRatioWholeSiteTensorOwnerAdmitted432:
    R'.admitted↔R.admitted:=by
  unfold ActualOldWholeSiteTensorRecord432.admitted
  simp only [actualOldRatioWholeSiteTensorOwnerEmbed432,Function.comp_apply,he]

theorem actualOldRatioWholeSiteTensorNewUnitNoLeg432(v:New)(hv:∀u:Old,e u≠v)
    (i:Leg):R'.owner i≠v:=hv(R.owner i)

variable [DecidableEq Old][DecidableEq New][DecidableEq Read]

theorem actualOldRatioWholeSiteTensorOldOwnerRead432(v:Old):
    actualOldWholeSiteTensorOwnerReadSet432 R' (e v)=
      actualOldWholeSiteTensorOwnerReadSet432 R v:=by
  unfold actualOldWholeSiteTensorOwnerReadSet432
  simp [actualOldRatioWholeSiteTensorOwnerEmbed432,Function.comp_apply,hg,e.injective.eq_iff]

theorem actualOldRatioWholeSiteTensorNewUnitGuardOnly432(v:New)(hv:∀u:Old,e u≠v):
    actualOldWholeSiteTensorOwnerReadSet432 R' v=(guard v).toFinset:=by
  unfold actualOldWholeSiteTensorOwnerReadSet432
  simp [actualOldRatioWholeSiteTensorOwnerEmbed432,Function.comp_apply,hv]

end
end Step17Source.Occupied.Marked
