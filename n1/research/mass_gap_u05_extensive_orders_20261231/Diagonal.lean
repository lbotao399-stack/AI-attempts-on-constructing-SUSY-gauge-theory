import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose

/-! A single dependent sequence catches failures of arbitrarily high exponents at increasing cutoffs. -/
noncomputable section
namespace LinkVolume
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Function
open scoped Classical
variable {X : ℕ → Type} {vol : ℕ → ℕ} {size : ∀ N, X N → ℕ}
variable {Q : ∀ N, X N → ℕ → Prop}

theorem failing_path (start : ∀ N, X N)
    (h : ¬ ∃ b, ∀ᶠ N in atTop, ∀ x, Q N x b) :
    ∃ (φ : ℕ → ℕ) (x : ∀ N, X N), StrictMono φ ∧ (∀ b, ¬ Q (φ b) (x (φ b)) b) ∧
      ∀ N, (¬ ∃ b, φ b = N) → x N = start N := by
  obtain ⟨φ,t,e⟩ := extraction_forall_of_frequently (P:=fun b N => ¬ ∀ x, Q N x b)
    (fun b => not_eventually.mp (fun u => h ⟨b,u⟩))
  have s (N : ℕ) : ∃ x : X N, (∀ b, φ b = N → ¬ Q N x b) ∧
      ((¬ ∃ b, φ b = N) → x = start N) := by
    by_cases r : ∃ b, φ b = N
    · obtain ⟨b,r⟩ := r
      subst N
      obtain ⟨x,u⟩ := not_forall.mp (e b)
      exact ⟨x,fun k v => by rwa [t.injective v],fun h => (h ⟨b,rfl⟩).elim⟩
    exact ⟨start N,fun b v => (r ⟨b,v⟩).elim,fun _ => rfl⟩
  choose x hx using s
  exact ⟨φ,x,t,fun b => (hx _).1 b rfl,fun N => (hx N).2⟩

#print axioms LinkVolume.failing_path

end LinkVolume
end
