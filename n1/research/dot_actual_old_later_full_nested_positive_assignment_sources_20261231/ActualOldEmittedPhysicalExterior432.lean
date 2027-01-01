import ActualOldLaterPhysicalRoleConditionalRawPrice432
import ActualOldChronologicalInheritedExterior432

/-! Reconstruct the actual OLD emitted exterior array from
its complete physical signed basis. This is downstream of
the true selected-component masked numerical read; it does
NOT replace that read by unrestricted global assignments.
No coefficient changes its actual emission/owner label by
being zero. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Ext" => OldInheritedExt432 N.val

/-- Exact output exterior basis re-entry at a carried external
subset. f is the actual previous raw (UNWEIGHTED) coefficient,
after the one physical used-coordinate integral and output
normalization. Nothing is integrated again in this map. -/
def actualOldEmittedExterior432 (f:Finset Mark→Basis→ℂ)(I:Finset Mark):Ext:=
  ∑A:Basis,f I A • actualOutputBasis A

theorem actualOldEmittedExterior_coeff432
    (f:Finset Mark→Basis→ℂ)(I:Finset Mark)(A:Basis):
    actualOutputCoefficient A (actualOldEmittedExterior432 f I)=f I A:=by
  classical
  unfold actualOldEmittedExterior432
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,actualOutputCoefficient,Module.Basis.coord_apply]
  simp

/-- Exact coefficient source price, retained at the same
basis label. The positive bound is supplied on the actual
masked read, raw h^degree normalization already performed. -/
theorem actualOldEmittedExterior_price432
    (f:Finset Mark→Basis→ℂ)(p:Finset Mark→Basis→ℝ)
    (h:∀I A,‖f I A‖≤p I A)(I:Finset Mark)(A:Basis):
    ‖actualOutputCoefficient A (actualOldEmittedExterior432 f I)‖≤p I A:=by
  rw [actualOldEmittedExterior_coeff432]
  exact h I A

end
end Step17Source.Occupied.Marked
