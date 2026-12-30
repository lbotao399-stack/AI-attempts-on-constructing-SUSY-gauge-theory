import SectorFourth.Pfaffian

/-! Expansions of the first pairing up to eight legs. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}

theorem wick2 (K : α → α → ℂ) (a b : α) :
    wickValue K [a,b] =
      K a b := by
  rw [wick_cons]
  simp [Fin.sum_univ_succ,wick_nil]

theorem wick4 (K : α → α → ℂ) (a b c d : α) :
    wickValue K [a,b,c,d] =
      K a b * wickValue K [c,d] -
      K a c * wickValue K [b,d] +
      K a d * wickValue K [b,c] := by
  rw [wick_cons]
  simp [Fin.sum_univ_succ,wick_nil]
  ring

theorem wick6 (K : α → α → ℂ) (a b c d e f : α) :
    wickValue K [a,b,c,d,e,f] =
      K a b * wickValue K [c,d,e,f] -
      K a c * wickValue K [b,d,e,f] +
      K a d * wickValue K [b,c,e,f] -
      K a e * wickValue K [b,c,d,f] +
      K a f * wickValue K [b,c,d,e] := by
  rw [wick_cons]
  simp [Fin.sum_univ_succ,wick_nil]
  ring

theorem wick8 (K : α → α → ℂ) (a b c d e f g h : α) :
    wickValue K [a,b,c,d,e,f,g,h] =
      K a b * wickValue K [c,d,e,f,g,h] -
      K a c * wickValue K [b,d,e,f,g,h] +
      K a d * wickValue K [b,c,e,f,g,h] -
      K a e * wickValue K [b,c,d,f,g,h] +
      K a f * wickValue K [b,c,d,e,g,h] -
      K a g * wickValue K [b,c,d,e,f,h] +
      K a h * wickValue K [b,c,d,e,f,g] := by
  rw [wick_cons]
  simp [Fin.sum_univ_succ,wick_nil]
  ring

#print axioms SectorFourth.wick2
#print axioms SectorFourth.wick4
#print axioms SectorFourth.wick6
#print axioms SectorFourth.wick8

end SectorFourth
end
