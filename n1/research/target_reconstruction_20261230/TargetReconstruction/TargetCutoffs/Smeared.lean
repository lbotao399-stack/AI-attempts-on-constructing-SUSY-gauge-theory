import TargetReconstruction.TargetCutoffs.Nodes

/-! # Smeared fields on the lattice of the target are observables -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {N : ℕ+}

theorem SiteFields.smeared_tame (F : SiteFields o N) (d : ℝ) (v : V) (f : Test) : Tame (F.smeared d v f) := by
  have h : ∀ (r : ℂ) v x, Tame fun U => r • F.φ v x U := fun r v x => Tame.map (F.tame v x) (r • LinearMap.id)
  exact Tame.sum _ fun x => Tame.map (Tame.add (h _ v x) (h _ (o.par v) x)) ((((d / N : ℝ) : ℂ)^4) • LinearMap.id)

/-- The smeared field as an observable. -/
def SiteFields.observable (F : SiteFields o N) (d : ℝ) (v : V) (f : Test) : Observables N := ⟨F.smeared d v f, F.smeared_tame d v f⟩

/-- A word is the expectation value of a product of observables. -/
theorem SiteFields.value_eq (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (E : Observables N →ₗ[ℂ] ℂ) (h : ∀ O, E O = expectation β c O.1) (w : Word V) :
    F.value d β c w = E (w.map fun e => F.observable d e.1 e.2).prod := by
  rw [h, SiteFields.value]
  congr 1
  funext U
  induction w with
  | nil => rfl
  | cons e w ih => simp only [List.map_cons, List.prod_cons, ih]; rfl

end
end TargetReconstruction
