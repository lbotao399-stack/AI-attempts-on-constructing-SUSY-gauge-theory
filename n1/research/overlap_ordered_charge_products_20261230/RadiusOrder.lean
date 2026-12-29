import Mathlib

/-!
# The moving maximum may occur at any position
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {I κ : Type}

/-- A unique maximal radius among the still localized insertions. -/
def wins (σ : I → κ → ℕ) (s : Finset κ) (j : κ) : Set I :=
  {i | ∀ y ∈ s, y ≠ j → σ i y < σ i j}

theorem winners (σ : I → κ → ℕ) (s : Finset κ) (ne : s.Nonempty)
    {f : Filter I} (diff : ∀ᶠ i in f, Set.InjOn (σ i) (s : Set κ)) :
    ∀ᶠ i in f, ∃ j ∈ s, i ∈ wins σ s j := by
  filter_upwards [diff] with i hi
  obtain ⟨j,hj,m⟩ := Finset.exists_max_image s (σ i) ne
  exact ⟨j,hj,fun y hy h => lt_of_le_of_ne (m y hy) (fun eq => h (hi hy hj eq))⟩

theorem below_winner {σ : I → κ → ℕ} {s : Finset κ} {f : Filter I}
    {j y : κ} (hy : y ∈ s) (diff : y ≠ j) :
    ∀ᶠ i in f ⊓ 𝓟 (wins σ s j), σ i y < σ i j :=
  eventually_inf_principal.mpr (.of_forall fun _ hit => hit y hy diff)

#print axioms LocalCharge.wins
#print axioms LocalCharge.winners
#print axioms LocalCharge.below_winner
end LocalCharge
