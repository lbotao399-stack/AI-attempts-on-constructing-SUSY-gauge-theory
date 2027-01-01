import ActualOldUncutPhysicalAliasWave432
import OriginalActualCenteredCellLabelCount851
import Mathlib.Data.Fintype.EquivFin

/-! Actual full periodic fine torus = true centered coarse parent
times exact Fin L^4 residue. This is a bijection (NOT merely the
upper bound on row incidence), including wrap. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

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
        · exact congrArg Prod.snd h
      · simp [Site,MidResidue,Fintype.card_pi,Fintype.card_prod,hNM]
        ring)

theorem actualOldUncutPhysicalCellSum432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (f:Site M.val→MidResidue L→ℂ):
    (∑x:Site N.val,f ((actualOldNativeSiteEquiv432 M).symm
      (nativeCenteredParent (m:=M.val) L x)) (registeredResidue L hL x))=
      ∑y:Site M.val,∑r:MidResidue L,f y r:=by
  rw [←Fintype.sum_prod_type]
  exact (actualOldUncutPhysicalCellEquiv432 L hL hNM).sum_comp (fun p=>f p.1 p.2)

end
end Step17Source.Occupied.Marked
