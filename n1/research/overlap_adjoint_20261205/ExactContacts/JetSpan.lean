import Mathlib.LinearAlgebra.Dual.Lemmas
import DerivativeFields.Linear

/-!
# Finite tests for the inclusion of two kernels

Each list is extracted from actual evaluations. No auxiliary
dual vector has to be accessible to the observer.
-/

noncomputable section
open Function Module
namespace ExactContacts.Jet

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def BasisRows (A : I → Dual ℂ V) {m : ℕ} (u : Fin m → I) :=
  Injective u ∧ LinearIndependent ℂ (A ∘ u) ∧
    Submodule.span ℂ (Set.range (A ∘ u)) = Submodule.span ℂ (Set.range A)

theorem basis_rows (A : I → Dual ℂ V) :
    ∃ m ≤ finrank ℂ V, ∃ u : Fin m → I, BasisRows A u := by
  classical
  obtain ⟨κ,a,t,b,h⟩ := exists_linearIndependent' ℂ A
  letI := h.finite
  letI := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  have g : finrank ℂ (Dual ℂ V) = finrank ℂ V := by
    change finrank ℂ (V →ₗ[ℂ] ℂ) = _
    simp [finrank_linearMap ℂ ℂ V ℂ]
  refine ⟨Fintype.card κ,g ▸ h.fintype_card_le_finrank,a ∘ e,t.comp e.injective,
    h.comp e e.injective,?_⟩
  have s : Set.range (A ∘ (a ∘ e)) = Set.range (A ∘ a) :=
    e.surjective.range_comp (A ∘ a)
  rw [s,b]

omit [FiniteDimensional ℂ V] in
theorem kill_iff (A : I → Dual ℂ V) (x : V) :
    x ∈ (Submodule.span ℂ (Set.range A)).dualCoannihilator ↔ ∀ i, A i x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun h i => h _ (Submodule.subset_span (Set.mem_range_self i)),fun h f a => ?_⟩
  have t : Submodule.span ℂ (Set.range A) ≤ LinearMap.ker (Dual.eval ℂ V x) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact t a

theorem span_iff (A : I → Dual ℂ V) (f : Dual ℂ V) :
    f ∈ Submodule.span ℂ (Set.range A) ↔ ∀ x, (∀ i, A i x = 0) → f x = 0 := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range A)),
    Submodule.mem_dualAnnihilator]
  simp only [kill_iff]

end ExactContacts.Jet
