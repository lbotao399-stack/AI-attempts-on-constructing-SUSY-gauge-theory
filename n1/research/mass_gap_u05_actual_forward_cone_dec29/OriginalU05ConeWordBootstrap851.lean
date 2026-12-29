import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
namespace XuGap.NativeSchwartz
/-- Original ForwardCone proof alternates the cone statement on words of
length m and the Ward statement on matrix elements of words of length 2m+2.
No converse inference at the same induction level or all-word Ward premise. -/
theorem originalU05ConeWordBootstrap851 (C I : ℕ → Prop)
    (base : C 0)
    (analyticWard : ∀ m, C m → I (2*m+2))
    (positivityCone : ∀ m, I (2*m+2) → C (m+1)) :
    (∀ m, C m) ∧ (∀ m, I (2*m+2)) := by
  have hc : ∀ m, C m := by
    intro m
    induction m with
    | zero => exact base
    | succ m ih => exact positivityCone m (analyticWard m ih)
  exact ⟨hc,fun m => analyticWard m (hc m)⟩

/-- At maximal word length 2m+2, among 2m+1 interior separation
coordinates only the middle split can require two states longer than m.
The middle coordinate must therefore be treated first (thin-plane). -/
theorem originalU05ConeWordSplit851 (m k : ℕ) (hk : k ≤ 2*m+2)
    (hm : k ≠ m+1) : k ≤ m ∨ 2*m+2-k ≤ m := by omega

#print axioms originalU05ConeWordBootstrap851
#print axioms originalU05ConeWordSplit851
end XuGap.NativeSchwartz
