import SectorFourth.Stationary
import SectorFourth.Small

/-! The only surviving spin contractions in a pair of insertions. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

def up (i : Site) (a : Colour) : Leg := ⟨i,a,false,false⟩

def dn (i : Site) (a : Colour) : Leg := ⟨i,a,false,true⟩

def edge (i j : Site) (a b : Colour) : ℂ :=
  if a = b ∧ plus i ≠ plus j then
    sign i / ((i.val : ℂ) - (j.val : ℂ))^3 else 0

theorem uu (i j : Site) (a b : Colour) : axis (up i a) (up j b) = 0 := by
  simp [axis,up]

theorem dd (i j : Site) (a b : Colour) : axis (dn i a) (dn j b) = 0 := by
  simp [axis,dn]

theorem ud (i j : Site) (a b : Colour) : axis (up i a) (dn j b) = edge i j a b := by
  simp [axis,up,dn,edge]

theorem du (i j : Site) (a b : Colour) : axis (dn i a) (up j b) = -edge i j a b := by
  simp [axis,up,dn,edge,neg_div]
  split <;> simp

theorem edge_zero (i : Site) (a b : Colour) : edge i i a b = 0 := by
  simp [edge]

theorem pair_value (i j : Site) (a b : Colour) :
    wickValue axis (fixedWord ![i,j] ![a,b]) = -(edge i j a b)^2 := by
  change wickValue axis [up i a,dn i a,up j b,dn j b] = _
  rw [wick4]
  simp only [wick2,uu,dd,ud,du,edge_zero]
  ring

#print axioms SectorFourth.up
#print axioms SectorFourth.dn
#print axioms SectorFourth.edge
#print axioms SectorFourth.uu
#print axioms SectorFourth.dd
#print axioms SectorFourth.ud
#print axioms SectorFourth.du
#print axioms SectorFourth.edge_zero
#print axioms SectorFourth.pair_value

end SectorFourth
end
