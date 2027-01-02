import TargetThinVolume.Vacuum

/-! The scalar numerator and vacuum are separate arguments. Partial sums may depend on the torus and use different finite families. Only the sums converge, with the vacuum held fixed. -/

namespace TargetThinVolume
noncomputable section
open Filter Topology
open scoped BigOperators
variable {C : Type} [Fintype C] {w ρ r M b U : ℝ} {k m : ℕ} {Z v : ℂ}
def series (C : Type) [Fintype C] (k m : ℕ) (w ρ r M U b : ℝ) (Z v : ℂ) : Prop :=
  ∃ (I : Type) (G : I → C → Finset (Fin k)) (F : I → C → Finset (Fin m))
      (d : Finset (Fin k) → ℝ) (α : I → ℝ) (z : Finset I → ℂ),
    ready d w ∧ (∀ i, 0 ≤ α i) ∧
    (∀ S, z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ (‖Z‖ * U ^ Fintype.card C) * ∏ i ∈ S, α i) ∧
    (∀ A : Finset I, (∑ i ∈ A, α i * cost d ρ r M G F i) ≤ Fintype.card C * b) ∧
    Tendsto (fun A : Finset I => ∑ S ∈ A.powerset, z S) atTop (𝓝 v)

theorem filled (h : series C k m w ρ r M U b Z v)
    (p : 0 < ρ) (t : 0 < r) (e : 1 ≤ M) (u : 0 ≤ U) (x : Z ≠ 0) :
    ‖v / Z‖ ≤ perCell k m w ρ r M U b ^ Fintype.card C := by
  classical
  obtain ⟨I,G,F,d,α,z,y,a,l,c,q⟩ := h
  apply le_of_tendsto (q.div_const Z).norm
  exact Eventually.of_forall fun A =>
    normalized y p t e (fun i _ => a i) u x (fun S _ => l S) (c A)

end
end TargetThinVolume

#print axioms TargetThinVolume.series
#print axioms TargetThinVolume.filled
