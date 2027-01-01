import ReadingFit.Menu

/-! The response to a profile at a root is indexed by its divided monomials. A scaled profile derivative shifts the multi-index with coefficient one. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

abbrev Responses (X : Type) := Multi → X
abbrev Inputs (V : ℕ → Type) (b : Bool) (d : ℕ) := (i : Menu b d) → V (level i)
abbrev Family (V : ℕ → Type) (X : Type) [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℂ (V n)] [AddCommGroup X] [Module ℂ X] :=
  (n : ℕ) → V n →ₗ[ℂ] Responses X

open scoped Classical

def shift (γ : Multi) : Module.End ℂ (Responses X) :=
  LinearMap.pi fun α => if γ ≤ α then LinearMap.proj (α-γ) else 0

theorem shift_at (γ : Multi) (x : Responses X) (α : Multi) :
    shift γ x α = if γ ≤ α then x (α-γ) else 0 := by
  by_cases e : γ ≤ α <;> simp [shift,e]

theorem no_shift (x : Responses X) : shift 0 x = x := by
  funext α
  rw [shift_at,if_pos (show (0:Multi) ≤ α from fun _ => Nat.zero_le _),tsub_zero]

theorem shift_sum (γ δ : Multi) (x : Responses X) :
    shift γ (shift δ x) = shift (γ+δ) x := by
  funext α
  rw [shift_at,shift_at]
  by_cases e : γ ≤ α
  · rw [if_pos e,shift_at,tsub_tsub]
    have k : δ ≤ α - γ ↔ γ + δ ≤ α := by
      constructor
      · intro v μ
        have a : γ μ ≤ α μ := e μ
        have h := v μ
        change δ μ ≤ α μ - γ μ at h
        change γ μ + δ μ ≤ α μ
        omega
      · intro v μ
        have h := v μ
        change γ μ + δ μ ≤ α μ at h
        change δ μ ≤ α μ - γ μ
        omega
    simp only [k]
  · have r : ¬ γ + δ ≤ α := fun v => e (fun μ => (Nat.le_add_right _ _).trans (v μ))
    rw [if_neg e,shift_at,if_neg r]

end ReadingFit

#print axioms ReadingFit.shift_at
#print axioms ReadingFit.no_shift
#print axioms ReadingFit.shift_sum
