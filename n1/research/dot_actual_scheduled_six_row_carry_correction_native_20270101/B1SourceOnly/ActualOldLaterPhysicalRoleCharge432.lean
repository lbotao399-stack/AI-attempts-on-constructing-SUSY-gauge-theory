import ActualOldLaterSelectedProvenanceCharge432

/-! Actual prior E / optional / K role dispatch. The inherited
mark grade hypothesis is reduced to the two genuinely inherited
prior emitted coefficient banks, not a charge assertion about an
arbitrary role callback. The original optional scalar role has
only empty external subset; later K is its own earlier emitted
flagged value, never a startup replacement. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{G E K Optional Mark:Type*}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))

theorem actualOldLaterPhysicalRoleGrade432(q:Mark→ZMod 4)(T:Prior)
    (hE:∀e,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldE e))
    (hK:∀k,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldK k))
    (r:Role):
    actualOldMarkedBankGrade432 q actualOldSignedCharge432
      (actualOldLaterPhysicalRoleEntry432 D SLog mult T r):=by
  rcases r with e|u|k
  · exact hE e
  · intro I
    unfold actualOldLaterPhysicalRoleEntry432
    by_cases he:I=∅
    · subst I
      simp only [if_pos rfl,Finset.sum_empty]
      exact actualOldExteriorChargeSmul432 actualOldSignedCharge432 0 _ _
        (actualOldExteriorChargeOne432 actualOldSignedCharge432)
    · simp only [if_neg he]
      exact actualOldExteriorChargeZero432 actualOldSignedCharge432 _
  · exact hK k

theorem actualOldLaterRoleListGrade432(q:Mark→ZMod 4)(T:Prior)
    (hE:∀e,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldE e))
    (hK:∀k,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldK k))
    (roles:List Role):
    ∀F∈roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult T),
      actualOldMarkedBankGrade432 q actualOldSignedCharge432 F:=by
  intro F hF
  obtain ⟨r,_,rfl⟩:=List.mem_map.mp hF
  exact actualOldLaterPhysicalRoleGrade432 D SLog mult q T hE hK r

end
end Step17Source.Occupied.Marked
