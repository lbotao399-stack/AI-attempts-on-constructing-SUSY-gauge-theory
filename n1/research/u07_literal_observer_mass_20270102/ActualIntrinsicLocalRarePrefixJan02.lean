import ActualExplicitRareRoleVariantsJan02
import ActualIntrinsicTracePhysicalChartJan02

/-! The genuine local companion/default rare prefix factors
are explicit intrinsic physical argument lists and selected
original finite ordinals. The same physical link may occur
more than once in the original product; the DISTINCT set
is used only for the one common Gaussian event. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR:Type}
 [Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Prefix" => Σargs:List (Link N.val),Fin args.length
variable (χrare:Link N.val→ℝ→ℝ)

/-- Direct local rare records: one actual companion or default
prefix at its original stored ordinal, none for the original
identity case. Malformed required ordinals are not identities:
the structural local decoder must supply the actual Fin witness. -/
def actualIntrinsicRareAtJan02(p:Option Prefix)(z:A.used→ℝ):ℝ:=
  match p with
  | none=>1
  | some p=>actualExplicitRareValueJan02 A χrare p.1 p.2 z

def actualIntrinsicLocalRareJan02(ps:List (Option Prefix))(z:A.used→ℝ):ℝ:=
  (ps.map (fun p=>actualIntrinsicRareAtJan02 A χrare p z)).prod

theorem actualIntrinsicRareFilterMapEqJan02(ps:List (Option Prefix))(z:A.used→ℝ):
    actualIntrinsicLocalRareJan02 A χrare ps z=
      ((ps.filterMap id).map (fun p=>actualExplicitRareValueJan02 A χrare p.1 p.2 z)).prod:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>cases p <;> simp [actualIntrinsicLocalRareJan02,actualIntrinsicRareAtJan02] at ih ⊢

def actualIntrinsicRareSelectedLinksJan02(ps:List (Option Prefix)):Finset (Link N.val):=
  ((ps.filterMap id).map (fun p=>p.1.get p.2)).toFinset

theorem actualIntrinsicRareSelectedPlateauZeroJan02(ps:List (Option Prefix))
    (z:A.used→ℝ)(e:Link N.val)(he:e∈actualIntrinsicRareSelectedLinksJan02 ps)
    (h:actualExplicitPhysicalRareProfileJan02 A χrare z e=1):
    actualIntrinsicLocalRareJan02 A χrare ps z=0:=by
  rw [actualIntrinsicRareFilterMapEqJan02]
  obtain ⟨p,hp,hp'⟩:=List.mem_map.mp (List.mem_toFinset.mp he)
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨p,hp,?_⟩
  unfold actualExplicitRareValueJan02
  rw [hp',h,sub_self,zero_mul]

end
end Step17Source.Occupied.Marked
