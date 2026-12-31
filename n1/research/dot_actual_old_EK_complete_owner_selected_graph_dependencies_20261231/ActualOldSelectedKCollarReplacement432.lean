import ActualOldCompleteRawMarkCarrier432
import OriginalActualExteriorCoefficientRead851

/-! Actual original startup K scalar collar subfactor in the
ordered selected K product. The base value is the existing
original complete K coefficient with this scalar subfactor
not yet inserted: signed state-rotation words and clipped
Wilson residual are left unchanged. No division by full K or k.
The original selected owner list is retained, not rebuilt
from individual path support. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
abbrev OldInheritedExt432(n:ℕ):=ExteriorAlgebra ℂ (SignedSlot (Slot n)→₀ℂ)

def actualOldOwnedCollarRoster432(A:D.Owner432):Finset (OldPlaquetteIndex n):=
  Finset.univ.filter (fun p=>∃hp:actualOldStartupTouched432 D.flags p,D.owner432 p hp=A)

theorem actualOldOwnedCollarRoster_mem432
    (A:D.Owner432)(p:OldPlaquetteIndex n):
    p∈actualOldOwnedCollarRoster432 D A ↔
      ∃hp:actualOldStartupTouched432 D.flags p,D.owner432 p hp=A:=by
  simp [actualOldOwnedCollarRoster432]

theorem actualOldOwnedCollarRoster_own432
    (p:OldPlaquetteIndex n)(hp:actualOldStartupTouched432 D.flags p):
    p∈actualOldOwnedCollarRoster432 D (D.owner432 p hp):=
  (actualOldOwnedCollarRoster_mem432 D _ p).mpr ⟨hp,rfl⟩

theorem actualOldOwnedCollarRoster_unique432
    (A A':D.Owner432)(p:OldPlaquetteIndex n)
    (ha:p∈actualOldOwnedCollarRoster432 D A)(hb:p∈actualOldOwnedCollarRoster432 D A'):
    A=A':=by
  obtain ⟨hp,ha⟩:=(actualOldOwnedCollarRoster_mem432 D A p).mp ha
  obtain ⟨hp',hb⟩:=(actualOldOwnedCollarRoster_mem432 D A' p).mp hb
  exact ha.symm.trans hb

/-- Actual same-owner complete K collar scalar, including
each true affected plaquette only once. All other K sources
remain in base, so zero factors never need division. -/
def actualOldOwnedCollarScalar432(U:Config n)(A:D.Owner432):ℂ:=
  ∏p∈actualOldOwnedCollarRoster432 D A,actualOldCollarFactor432 p U

def actualOldOwnedCollarScalarReplace432(U:Config n)(A:D.Owner432)
    (p:OldPlaquetteIndex n)(v:ℂ):ℂ:=
  if p∈actualOldOwnedCollarRoster432 D A then
    v*∏q∈(actualOldOwnedCollarRoster432 D A).erase p,actualOldCollarFactor432 q U
  else actualOldOwnedCollarScalar432 D U A

theorem actualOldOwnedCollarScalarReplaceOriginal432
    (U:Config n)(A:D.Owner432)(p:OldPlaquetteIndex n):
    actualOldOwnedCollarScalarReplace432 D U A p (actualOldCollarFactor432 p U)=
      actualOldOwnedCollarScalar432 D U A:=by
  unfold actualOldOwnedCollarScalarReplace432
  split
  · rename_i hp
    exact Finset.mul_prod_erase _ _ hp
  · rfl

/-- One same actual selected K coefficient: change its already
existing owned collar scalar ONLY when the selected true raw
mark's physical carrier is this owner. base keeps the actual
Wilson, state-rotation, occurrence and full numerical reads. -/
def actualOldSelectedKValue432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ))(A:D.Owner432):
    OldInheritedExt432 n:=
  (match hit with
    | none=>actualOldOwnedCollarScalar432 D U A
    | some (B,p,v)=>if A=B then actualOldOwnedCollarScalarReplace432 D U A p v
      else actualOldOwnedCollarScalar432 D U A) • base A

def actualOldSelectedKProduct432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)
    (hit:Option (D.Owner432×OldPlaquetteIndex n×ℂ))
    (owners:List D.Owner432):OldInheritedExt432 n:=
  (owners.map (actualOldSelectedKValue432 D U base hit)).prod

theorem actualOldSelectedKNoHit432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)(A B:D.Owner432)
    (p:OldPlaquetteIndex n)(v:ℂ)(hne:A≠B):
    actualOldSelectedKValue432 D U base (some (B,p,v)) A=
      actualOldSelectedKValue432 D U base none A:=by
  simp [actualOldSelectedKValue432,hne]

theorem actualOldSelectedKOwnHit432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)(p:OldPlaquetteIndex n)
    (hp:actualOldStartupTouched432 D.flags p)(v:ℂ):
    actualOldSelectedKValue432 D U base
      (some (D.owner432 p hp,p,v)) (D.owner432 p hp)=
      (v*∏q∈(actualOldOwnedCollarRoster432 D (D.owner432 p hp)).erase p,
        actualOldCollarFactor432 q U) • base (D.owner432 p hp):=by
  simp [actualOldSelectedKValue432,actualOldOwnedCollarScalarReplace432,
    actualOldOwnedCollarRoster_own432]

/-- Same exact selected K order; if the original owner is not
in a queried list (e.g. another disjoint component), no
coefficient in that list changes. -/
theorem actualOldSelectedKProductAway432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)(B:D.Owner432)
    (p:OldPlaquetteIndex n)(v:ℂ)(owners:List D.Owner432)
    (hn:B∉owners):
    actualOldSelectedKProduct432 D U base (some (B,p,v)) owners=
      actualOldSelectedKProduct432 D U base none owners:=by
  induction owners with
  | nil=>rfl
  | cons A l ih=>
    simp only [actualOldSelectedKProduct432,List.map_cons,List.prod_cons,List.mem_cons,not_or] at *
    rw [actualOldSelectedKNoHit432 D U base A B p v (Ne.symm hn.1),ih hn.2]

/-- Exact single owner occurrence in the SAME existing selected
K list. No second mark at another owner, no reordering. The
original disjoint packing supplies owner.Nodup. -/
theorem actualOldSelectedKProductOwnHit432(U:Config n)
    (base:D.Owner432→OldInheritedExt432 n)(p:OldPlaquetteIndex n)
    (hp:actualOldStartupTouched432 D.flags p)(v:ℂ)
    (prefix suffix:List D.Owner432)
    (hn:(prefix++[D.owner432 p hp]++suffix).Nodup):
    actualOldSelectedKProduct432 D U base (some (D.owner432 p hp,p,v))
      (prefix++[D.owner432 p hp]++suffix)=
      actualOldSelectedKProduct432 D U base none prefix*
      ((v*∏q∈(actualOldOwnedCollarRoster432 D (D.owner432 p hp)).erase p,
        actualOldCollarFactor432 q U) • base (D.owner432 p hp))*
      actualOldSelectedKProduct432 D U base none suffix:=by
  have hpre:D.owner432 p hp∉prefix:=by
    simp only [List.nodup_append,List.nodup_cons,List.nodup_nil,and_true,List.disjoint_left,
      List.mem_singleton] at hn
    aesop
  have hsuf:D.owner432 p hp∉suffix:=by
    simp only [List.nodup_append,List.nodup_cons,List.nodup_nil,and_true,List.disjoint_left,
      List.mem_singleton] at hn
    aesop
  unfold actualOldSelectedKProduct432
  simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
  rw [actualOldSelectedKOwnHit432 D U base p hp v]
  rw [show _=(prefix.map (actualOldSelectedKValue432 D U base none)).prod from
    actualOldSelectedKProductAway432 D U base _ p v prefix hpre,
    show _=(suffix.map (actualOldSelectedKValue432 D U base none)).prod from
    actualOldSelectedKProductAway432 D U base _ p v suffix hsuf]

end
end Step17Source.Occupied.Marked
