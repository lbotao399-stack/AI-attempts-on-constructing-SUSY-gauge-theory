import RadiusMin

/-!
# From a filter estimate to one threshold uniform over all tuples
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {κ : Type} {S : Finset κ}

def tuples (S : Finset κ) (ne : S.Nonempty) : Filter (κ → ℕ) :=
  comap (leastIndex S ne id) atTop ⊓ 𝓟 {σ | Set.InjOn σ (S : Set κ)}

theorem tuples_distinct (ne : S.Nonempty) :
    ∀ᶠ σ in tuples S ne, Set.InjOn σ (S : Set κ) :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem tuples_grow (ne : S.Nonempty) (j : κ) (hj : j ∈ S) :
    Tendsto (fun σ => σ j) (tuples S ne) atTop :=
  tendsto_atTop_mono (fun i => least_le (σ := id) ne hj i)
    (tendsto_comap.mono_left inf_le_left)

theorem tuples_all (ne : S.Nonempty) {p : (κ → ℕ) → Prop}
    (h : ∀ᶠ σ in tuples S ne, p σ) :
    ∃ N : ℕ, ∀ σ : κ → ℕ, Set.InjOn σ (S : Set κ) → (∀ j ∈ S, N ≤ σ j) → p σ := by
  obtain ⟨N, all⟩ := eventually_atTop.1 (eventually_comap.mp (eventually_inf_principal.mp h))
  exact ⟨N, fun σ diff grow => all _ (Finset.le_inf' ne σ grow) σ rfl diff⟩

#print axioms LocalCharge.tuples
#print axioms LocalCharge.tuples_distinct
#print axioms LocalCharge.tuples_grow
#print axioms LocalCharge.tuples_all
end LocalCharge
