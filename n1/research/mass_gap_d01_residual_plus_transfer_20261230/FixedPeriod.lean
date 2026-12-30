import MassLift.Coordinates

/-! Use the eventual joint bound at each fixed large period. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module

theorem stages_inhabited : stages.NeBot := by
  rw [neBot_iff]
  intro he
  have h : ∀ᶠ _ in stages, False := by rw [he]; exact eventually_bot
  rw [stages, eventually_curry_iff] at h
  obtain ⟨_, a⟩ := h.exists
  exact a.exists.choose_spec

theorem at_each {Q : ℕ → ℕ → Prop} :
    (∀ᶠ p in stages, Q p.1 p.2) ↔ ∀ᶠ i in atTop, ∀ᶠ N in atTop, Q i N :=
  Iff.rfl

variable {d : ℕ} {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The same conclusion as variable_read inside the inner limit.
In particular oscillation of the coordinates cannot destroy that limit. -/
theorem fixed_read (e : Basis (Fin d) ℂ D) {x : ℕ × ℕ → Fin d → ℂ} {B : ℝ}
    (hx : ∀ᶠ p in stages, ‖x p‖ ≤ B) (f : ℕ × ℕ → D →ₗ[ℂ] ℂ)
    (h : ∀ V, Vanish fun i N => f (i,N) V) :
    Vanish fun i N => f (i,N) (e.equivFun.symm (x (i,N))) := by
  have hc : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖x (i,N)‖ ≤ B := hx
  have hv : ∀ᶠ i in atTop, ∀ j : Fin d, Tendsto (fun N => f (i,N) (e j)) atTop (𝓝 0) :=
    eventually_all.mpr (fun j => h (e j))
  unfold Vanish
  filter_upwards [hc,hv] with i a b
  apply (stable (x := fun N => x (i,N)) a (A := fun N j => f (i,N) (e j)) b).congr'
  exact Eventually.of_forall fun N => read_coordinates e (f (i,N)) (x (i,N))

#print axioms MassLift.stages_inhabited
#print axioms MassLift.at_each
#print axioms MassLift.fixed_read

end MassLift
end
