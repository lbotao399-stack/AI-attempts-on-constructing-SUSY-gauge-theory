import TimeForms.Components

/-! Translation invariance for arbitrary selected limits and conditional reflection for the massive construction. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000


def Claim : Prop := TranslationTest ∧ Construction ∧ Shared ∧ Transfer

theorem verified : TimeForms.Claim :=
  ⟨translation_test,construction,shared,transfer⟩

#print axioms TimeForms.Claim
#print axioms TimeForms.verified

end TimeForms
end
