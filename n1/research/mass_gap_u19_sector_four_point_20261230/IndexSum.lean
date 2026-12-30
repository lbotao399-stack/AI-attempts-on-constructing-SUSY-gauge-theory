import SectorFourth.Bilinear

/-! Enumerating one independent colour at each chiral insertion. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem colour_succ (G : (Fin (k + 1) → Colour) → ℂ) :
    (∑ f, G f) = ∑ a, ∑ f : Fin k → Colour, G (Fin.cons a f) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Colour)) G, Fintype.sum_prod_type]
  rfl

theorem colour_two (G : (Fin 2 → Colour) → ℂ) :
    (∑ f, G f) = ∑ a, ∑ b, G ![a,b] := by
  simp only [colour_succ, Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rfl

theorem colour_four (G : (Fin 4 → Colour) → ℂ) :
    (∑ f, G f) = ∑ a, ∑ b, ∑ c, ∑ d, G ![a,b,c,d] := by
  simp only [colour_succ, Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rfl

#print axioms SectorFourth.colour_succ
#print axioms SectorFourth.colour_two
#print axioms SectorFourth.colour_four

end SectorFourth
end
