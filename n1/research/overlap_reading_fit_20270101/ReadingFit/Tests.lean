import ReadingFit.Fit
import ReadingFit.Turn

/-! Coordinates for Fields (3). The sample keeps the curvature tests fixed and includes their link derivatives. Only the bare sample and the target coefficient carry the diagonal spin action. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

structure Tests (X : Type) (V : ℕ → Type) [AddCommGroup X] [Module ℂ X]
    [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)] where
  probes : Type
  orders : probes → List ℕ
  symbol : Symbol
  origin : AtOrigin symbol
  sample : probes → X →ₗ[ℂ] ArrayRow
  read : ∀ n, X →ₗ[ℂ] V n
  turn : Module.End ℂ X
  spin : ∀ n, Module.End ℂ (V n)
  component : ∀ n : ℕ, ∀ a l, curvature (orders a) + weight l = n → V n →ₗ[ℂ] ℂ
  separate : ∀ n, 0 < n → ∀ v : V n, (∀ a l e, component n a l e v = 0) → v = 0
  evaluate : ∀ n, 0 < n → ∀ a l e x, component n a l e (read n x) = tensor symbol (sample a x) l
  before : ∀ a x, sample a (turn x) = rho (sample a x)
  after : ∀ n, 0 < n → ∀ a l e v, component n a l e (spin n v) = phase l * component n a l e v

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

theorem nonempty (r : List ℕ) (l : Word) :
    0 < curvature r + weight l ↔ (r ≠ [] ∨ l ≠ []) := by
  cases r <;> cases l <;> simp [curvature,weight]

theorem accept_iff (b : Bool) (d : ℕ) (r : List ℕ) (α : Multi) (l : Word) :
    accept b d (curvature r + weight l) α ↔ retain b d r α l := by
  simp only [accept,retain,nonempty,total]
  by_cases e : α = 0
  · simp [e,mass_zero]
  · simp [e]

theorem Tests.check (T : Tests X V) {n : ℕ} (h : 0 < n) {v w : V n}
    (p : ∀ a l e, T.component n a l e v = T.component n a l e w) : v = w := by
  apply sub_eq_zero.mp
  apply T.separate _ h
  intro a l e
  rw [map_sub,p a l e,sub_self]

end ReadingFit

#print axioms ReadingFit.nonempty
#print axioms ReadingFit.accept_iff
#print axioms ReadingFit.Tests.check
