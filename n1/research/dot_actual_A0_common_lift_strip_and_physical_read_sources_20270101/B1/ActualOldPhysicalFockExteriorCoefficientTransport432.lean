import ActualOldPhysicalFockSignedExteriorAction432

/-! Actual finite canonical exterior coefficient rebind under
the original proper/improper/charge Fock open-word maps.
A spin rotation is a finite linear combination of basis
coefficients, not a permutation. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "f"=>Slot M.val
local notation "O"=>SignedSlot f
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualOldPhysicalExteriorCoefficientMove432
    (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
    (hσ:∀c:ℂ,∀F:Ext,Φ(c•F)=σ c•Φ F)(F:Ext)(B:Finset O):
    actualOutputCoefficient B (Φ F)=
      ∑A:Finset O,σ(actualOutputCoefficient A F)*
        actualOutputCoefficient B (Φ(actualOutputBasis A)):=by
  conv_lhs=>rw [←actualBasisExpansion F]
  simp_rw [map_sum,hσ,map_sum,map_smul,smul_eq_mul]

theorem actualOldPhysicalProperFockCoefficient432(R:Matrix f f ℂ)(F:Ext)(B:Finset O):
    actualOutputCoefficient B (actualOldPhysicalProperFockExterior432 R F)=
      ∑A:Finset O,actualOutputCoefficient A F*
        actualOutputCoefficient B (actualOldPhysicalProperFockExterior432 R (actualOutputBasis A)):=
  actualOldPhysicalExteriorCoefficientMove432 (RingHom.id ℂ) _
    (actualOldPhysicalProperFockSmul432 R) F B

theorem actualOldPhysicalImproperFockCoefficient432(R:Matrix f f ℂ)(F:Ext)(B:Finset O):
    actualOutputCoefficient B (actualOldPhysicalImproperFockExterior432 R F)=
      ∑A:Finset O,star(actualOutputCoefficient A F)*
        actualOutputCoefficient B (actualOldPhysicalImproperFockExterior432 R (actualOutputBasis A)):=
  actualOldPhysicalExteriorCoefficientMove432 (starRingEnd ℂ) _
    (actualOldPhysicalImproperFockSmul432 R) F B

theorem actualOldPhysicalChargeFockCoefficient432(J:Matrix f f ℂ)(F:Ext)(B:Finset O):
    actualOutputCoefficient B (actualOldPhysicalChargeFockExterior432 J F)=
      ∑A:Finset O,star(actualOutputCoefficient A F)*
        actualOutputCoefficient B (actualOldPhysicalChargeFockExterior432 J (actualOutputBasis A)):=
  actualOldPhysicalExteriorCoefficientMove432 (starRingEnd ℂ) _
    (actualOldPhysicalChargeFockSmul432 J) F B

end
end Step17Source.Occupied.Marked
