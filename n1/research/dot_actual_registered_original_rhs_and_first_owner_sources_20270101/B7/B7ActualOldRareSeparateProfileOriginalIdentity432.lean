import B7ActualOldOneUsedRareChosenExtra432
import ActualOldOccupiedPhysicalGuardedPrior432

/-! Literal primary §11.1(5), p.141. The smaller χrare
profiles are NOT the original χint or background profiles.
The product of all χrare is supported strictly inside the
zero region of the original h. Only under this actual
zero-region receipt is h*(1-product χrare)=h, and then
the original representative branch is h times the one
ordered telescope summand. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section

variable {N:ℕ+}{I RR O:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (R:ActualOldRareSelectedRead432 A (O:=O))
variable (χrare:Link N.val→ℝ→ℝ)

def actualOldRareJointProfile432(z:Used→ℝ)(o:O):ℝ:=
  ((R.args o).map (actualOldRareProfile432 A χrare z)).prod

theorem actualOldRareScalarComplementIdentity432
    (z:Used→ℝ)(o:O)(h:ℂ)
    (hZero:actualOldRareJointProfile432 A R χrare z o≠0→h=0):
    ((1-actualOldRareJointProfile432 A R χrare z o:ℝ):ℂ)*h=h:=by
  by_cases hp:actualOldRareJointProfile432 A R χrare z o=0
  · simp [hp]
  · simp [hZero hp]

theorem actualOldRareTelescopeScalarSum432
    (z:Used→ℝ)(o:O)(h:ℂ)
    (hZero:actualOldRareJointProfile432 A R χrare z o≠0→h=0):
    (((actualOldRareVariantList432
      ((R.args o).map (actualOldRareProfile432 A χrare z))).map
        (fun a=>(a:ℂ)*h)).sum)=h:=by
  rw [List.sum_map_mul_right,←Complex.ofReal_list_sum,
    actualOldRareVariantListSum432]
  exact actualOldRareScalarComplementIdentity432 A R χrare z o h hZero

variable {E K Optional Mark:Type}{mult:E→ℕ}
variable [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (RRare:Finset Copy)
variable (Rcopy:ActualOldRareSelectedRead432 A (O:=RRare))

/-- Keep the whole original guarded E prior. For a genuinely
selected companion with a chosen χrare representative,
multiply its exterior coefficient linearly by that actual
chosen factor. The strict zero-germ receipt is separate
and concerns this ORIGINAL companion, not bare E or its
principal. K and current optional structural units unchanged.
Use only actual chosen component roster, not all E copies. -/
def actualOldPriorRareSelected432(P:Prior)(z:Used→ℝ):Prior where
  oldE e J:=if he:e∈RRare then
    (actualOldRareChosenVariant432 A Rcopy χrare z ⟨e,he⟩:ℂ) • P.oldE e J
    else P.oldE e J
  oldK:=P.oldK
  optional:=P.optional

theorem actualOldPriorRareSelectedOptional432(P:Prior)(z:Used→ℝ)(q:Optional):
    (actualOldPriorRareSelected432 A χrare RRare Rcopy P z).optional q=P.optional q:=rfl

theorem actualOldPriorRareSelectedE432(P:Prior)(z:Used→ℝ)(e:Copy)(J:Finset Mark)
    (he:e∈RRare):
    (actualOldPriorRareSelected432 A χrare RRare Rcopy P z).oldE e J=
      (actualOldRareChosenVariant432 A Rcopy χrare z ⟨e,he⟩:ℂ) • P.oldE e J:=by
  simp [actualOldPriorRareSelected432,he]

/-- Exact exterior version of original support identity. -/
theorem actualOldRareExteriorComplementIdentity432
    (z:Used→ℝ)(e:RRare)(H:OldInheritedExt432 N.val)
    (hZero:actualOldRareJointProfile432 A Rcopy χrare z e≠0→H=0):
    ((1-actualOldRareJointProfile432 A Rcopy χrare z e:ℝ):ℂ) • H=H:=by
  by_cases hp:actualOldRareJointProfile432 A Rcopy χrare z e=0
  · simp [hp]
  · simp [hZero hp]

end
end Step17Source.Occupied.Marked
