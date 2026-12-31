import OriginalFields.Components

/-! Recover both field assumptions on the original massive or massless programme. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000


def Claim : Prop := Centering ∧ Ordinary ∧ FromFour ∧ SectorFields

theorem verified : OriginalFields.Claim :=
  ⟨centering,ordinary,from_four,sector_fields⟩

#print axioms OriginalFields.Claim
#print axioms OriginalFields.verified

end OriginalFields
end
