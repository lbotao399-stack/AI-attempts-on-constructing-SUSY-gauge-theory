import LinkVolume.Diagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recover one uniform exponent even if the hypothesized bounds use a separate exponent for each subextensive path. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Function
open scoped Classical
variable {X : ℕ → Type} {vol : ℕ → ℕ} {size : ∀ N, X N → ℕ}
variable {Q : ∀ N, X N → ℕ → Prop}

def Thin (d vol : ℕ → ℕ) : Prop := ∀ m : ℕ, ∀ᶠ N in atTop, m*d N < vol N

theorem path_test (start : ∀ N, X N)
    (base : Thin (fun N => size N (start N)) vol)
    (mono : ∀ᶠ N in atTop, ∀ x, Monotone (Q N x))
    (large : ∀ m : ℕ, ∃ b, ∀ᶠ N in atTop, ∀ x, vol N ≤ m*size N x → Q N x b) :
    (∃ b, ∀ᶠ N in atTop, ∀ x, Q N x b) ↔
      ∀ x : ∀ N, X N, Thin (fun N => size N (x N)) vol →
        ∃ b, ∀ᶠ N in atTop, Q N (x N) b := by
  constructor
  · rintro ⟨b,t⟩ x _
    exact ⟨b,t.mono (fun N h => h (x N))⟩
  intro v
  by_contra h
  obtain ⟨φ,x,t,f,z⟩ := failing_path start h
  have low : Thin (fun N => size N (x N)) vol := by
    intro m
    obtain ⟨b,e⟩ := large m
    filter_upwards [base m,mono,e,eventually_ge_atTop (φ b)] with N w a q r
    by_cases g : ∃ k, φ k = N
    · obtain ⟨k,rfl⟩ := g
      exact lt_of_not_ge (fun s => f k (a _ (t.le_iff_le.mp r) (q _ s)))
    simpa only [z N g] using w
  obtain ⟨b,w⟩ := v x low
  obtain ⟨k,d,o,p⟩ := ((eventually_ge_atTop b).and (t.tendsto_atTop.eventually
    (mono.and w))).exists
  exact f k (o _ d p)

#print axioms LinkVolume.Thin
#print axioms LinkVolume.path_test

end LinkVolume
end
