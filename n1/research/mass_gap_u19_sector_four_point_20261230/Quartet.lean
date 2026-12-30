import SectorFourth.Pairing

/-! Expansion for the alternating chiral word. The two perfect matchings interfere. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem edges02 (a c : Colour) : edge 0 2 a c = 0 := by
  simp [edge,show plus 0 = plus 2 from rfl]

theorem edges13 (b d : Colour) : edge 1 3 b d = 0 := by
  simp [edge,show plus 1 = plus 3 from rfl]

theorem quartet_value (a b c d : Colour) :
    wickValue axis (fixedWord ![0,1,2,3] ![a,b,c,d]) =
      (edge 0 1 a b * edge 2 3 c d - edge 0 3 a d * edge 1 2 b c)^2 := by
  change wickValue axis [up 0 a,dn 0 a,up 1 b,dn 1 b,up 2 c,dn 2 c,up 3 d,dn 3 d] = _
  simp only [wick8,wick6,wick4,wick2,uu,dd,ud,du,edge_zero,edges02,edges13,
    mul_zero,zero_mul,zero_sub,add_zero,zero_add,sub_zero,neg_zero]
  ring

#print axioms SectorFourth.edges02
#print axioms SectorFourth.edges13
#print axioms SectorFourth.quartet_value

end SectorFourth
end
