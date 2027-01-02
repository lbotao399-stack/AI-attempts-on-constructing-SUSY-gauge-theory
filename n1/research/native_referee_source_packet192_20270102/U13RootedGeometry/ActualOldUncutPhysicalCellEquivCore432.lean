import OriginalActualCenteredCellDigitCore851
import Mathlib.Data.Fintype.EquivFin

/-! Exact original old physical cell coordinate definitions and
bijection. The only omitted imports are unrelated numerical wave
symbols; combine by importing this core instead of duplicate defs. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
abbrev MidResidue (L:ℕ):=Fin 4→Fin L
def registeredResidue {n:ℕ}(L:ℕ)(hL:0<L)(x:Site n):MidResidue L:=
  fun i=>⟨((coord x i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩
def actualCenteredMidResidue (L:ℕ)(r:MidResidue L):LiftVector:=
  fun μ=>((r μ).val:ℤ)-(((L-1)/2:ℕ):ℤ)
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldNativeSiteEquiv432(M:ℕ+):Site M.val≃NativeSite M.val where
  toFun:=toNativeSite
  invFun s:=
    (⟨(s 0).val,ZMod.val_lt _⟩,⟨(s 1).val,ZMod.val_lt _⟩,
      ⟨(s 2).val,ZMod.val_lt _⟩,⟨(s 3).val,ZMod.val_lt _⟩)
  left_inv x:=by
    rcases x with ⟨x0,x1,x2,x3⟩
    simp [toNativeSite,coord,Fin.ext_iff,Nat.mod_eq_of_lt x0.isLt,Nat.mod_eq_of_lt x1.isLt,
      Nat.mod_eq_of_lt x2.isLt,Nat.mod_eq_of_lt x3.isLt]
  right_inv s:=by
    funext i
    fin_cases i <;> simp [toNativeSite,coord,ZMod.natCast_zmod_val]


def actualOldUncutPhysicalCellEquiv432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val):
    Site N.val≃(Site M.val×MidResidue L):=
  Equiv.ofBijective (fun x=>((actualOldNativeSiteEquiv432 M).symm
    (nativeCenteredParent (m:=M.val) L x),registeredResidue L hL x)) (by
      apply (Fintype.bijective_iff_injective_and_card _).2
      constructor
      · intro x y h
        apply nativeCenteredDigitInjective L hL hNM
        apply Prod.ext
        · exact (actualOldNativeSiteEquiv432 M).symm.injective (congrArg Prod.fst h)
        · exact congrArg (fun p:Site M.val×MidResidue L=>p.2) h
      · simp [Site,MidResidue,Fintype.card_pi,Fintype.card_prod,hNM]
        ring)

theorem actualOldUncutPhysicalCellSum432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (f:Site M.val→MidResidue L→ℂ):
    (∑x:Site N.val,f ((actualOldNativeSiteEquiv432 M).symm
      (nativeCenteredParent (m:=M.val) L x)) (registeredResidue L hL x))=
      ∑y:Site M.val,∑r:MidResidue L,f y r:=by
  calc
    _=∑p:Site M.val×MidResidue L,f p.1 p.2:=
      (actualOldUncutPhysicalCellEquiv432 L hL hNM).sum_comp (fun p=>f p.1 p.2)
    _=_:=Fintype.sum_prod_type (fun p:Site M.val×MidResidue L=>f p.1 p.2)

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeSiteEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldUncutPhysicalCellEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldUncutPhysicalCellSum432
