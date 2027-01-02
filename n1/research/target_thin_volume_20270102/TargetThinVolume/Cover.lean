import TargetThinVolume.Product

/-! Unique occurrence is required only for a term that contributes to the selected exterior coefficient. Both species of labels can cross cell boundaries. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {C I : Type} [Fintype C] {m : ℕ} {r : ℝ} {d : Finset (Fin k) → ℝ}
  {G : I → C → Finset (Fin k)} {F : I → C → Finset (Fin m)}
  {A S : Finset I}
def exactCover (S : Finset I) (G : I → C → Finset (Fin k)) : Prop :=
  ∀ (c : C) (j : Fin k), ∃! i : ↥S, j ∈ G i c

omit [Fintype C] in
theorem route [DecidableEq I] (h : exactCover S G) :
    ∃ g : C → Fin k → ↥S, ∀ i : ↥S, ∀ c, part (g c) i = G i c := by
  choose g a u using h
  refine ⟨g, fun i c => ?_⟩
  ext j
  simp only [part,mem_filter,mem_univ,true_and]
  constructor
  · intro e
    rw [← e]
    exact a c j
  · exact fun t => (u c j i t).symm

def cost (d : Finset (Fin k) → ℝ) (ρ r M : ℝ) (G : I → C → Finset (Fin k))
    (F : I → C → Finset (Fin m)) (i : I) : ℝ :=
  ∏ c, (weight d ρ M (G i c) * r ^ (F i c).card)

theorem cover_bound (h : ready d w) (p : 0 ≤ ρ) (b : 0 ≤ r) (z : 1 ≤ M)
    (g : exactCover S G) (f : exactCover S F) :
    base k m w ρ r M ^ Fintype.card C ≤ ∏ i ∈ S, cost d ρ r M G F i := by
  classical
  obtain ⟨v,l⟩ := route g
  obtain ⟨u,t⟩ := route f
  rw [← prod_attach S]
  refine (product_bound h p b z v u).trans_eq ?_
  refine prod_congr rfl (fun i _ => ?_)
  simp only [blockWeight,localWeight,l,t,cost]

end
end TargetThinVolume

#print axioms TargetThinVolume.exactCover
#print axioms TargetThinVolume.route
#print axioms TargetThinVolume.cost
#print axioms TargetThinVolume.cover_bound
