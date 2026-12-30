import SectorFourth.Schedule

/-! A conditional route to the exact sector node, with both options for the sea mass. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}

def Claim : Prop :=
  ∀ P : Programme, Products → P.Tie → P.FieldOperators → P.LorentzRestored →
    ShortDistanceInput P → P.CumulantSectors

theorem verified : Claim := fun _ hp ht hf hl hu => grid_cumulant hp ht hf hl hu

#print axioms SectorFourth.Claim
#print axioms SectorFourth.verified

end SectorFourth
end
