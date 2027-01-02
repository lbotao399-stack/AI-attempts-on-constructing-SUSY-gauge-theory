import ActualOldInheritedChosenBasisProvenance432
import ActualOldOccupiedPhysicalGuardedPrior432
import ActualOldLaterSelectedPhysicalRoleOutputWeight432

/-! Exact actual principal scalar extraction from the original
chosen provenance recursion, before summing any coordinate
basis or alternating matching. The same actual one-Used
prior bank supplies the unmasked germ. Source-only pending native
replay. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark Role:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Bs"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val
variable (odd:Mark→Bool)(f:Role→Finset Mark→Ext)(α:Role→ℂ)

/-- Scaling one numbered original role by its physical scalar
is linear at its selected canonical-basis coefficient. The
literal old recursion carries all external and exterior signs;
they are not separately rederived or moved across other roles. -/
theorem actualExplicitPrincipalProvenanceScaleJan02
    (roles:List Role)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (A:Bs)(bs:List (Bs×Bs)):
    actualOldInheritedChosenProvenance432 odd
      (roles.map (fun r J=>α r • f r J)) I cs A bs=
      (roles.map α).prod*actualOldInheritedChosenProvenance432 odd
        (roles.map f) I cs A bs:=by
  classical
  induction roles generalizing I cs A bs with
  | nil => cases cs <;> cases bs <;> simp [actualOldInheritedChosenProvenance432]
  | cons r roles ih =>
    cases cs with
    | nil => simp [actualOldInheritedChosenProvenance432]
    | cons ij cs =>
      cases bs with
      | nil => simp [actualOldInheritedChosenProvenance432]
      | cons bc bs =>
        by_cases h:Disjoint ij.1 ij.2∧ij.1∪ij.2=I
        · simp only [List.map_cons,List.prod_cons,actualOldInheritedChosenProvenance432,
            if_pos h,map_smul,smul_eq_mul]
          rw [ih]
          ring
        · simp [actualOldInheritedChosenProvenance432,h]

variable {E K Optional:Type}{mult:E→ℕ}
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (T:Prior)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))

/-- This is the literal actual numbered occupied E principal,
including its true remote/protected receipt, on the same raw U.
No quotient by a possibly zero hard/noise profile. -/
theorem actualExplicitSelectedPrincipalScalarJan02(c:Copy)(J:Finset Mark)
    (h:R.variant c=.principal):
    (actualOldOccupiedGuardedPrior432 T R).oldE c J=
      (R.intE c:ℂ) • T.oldE c J:=by
  have hr:R.remote c=true:=by
    have hv:=R.valid c
    rw [h] at hv
    exact hv
  change actualOldOccupiedESelected432 (R.variant c) (R.good c) (R.hardE c) (R.intE c)
    (T.oldE c J)=_
  rw [h]
  exact actualOldOccupiedEPrincipalProtected432 (R.intE c) (R.hardE c) (R.good c)
    (T.oldE c J) (R.principalMargin c hr)

end
end Step17Source.Occupied.Marked
