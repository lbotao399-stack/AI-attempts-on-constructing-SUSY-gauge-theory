import Guarded.LinearChoice
import Guarded.Selections
import ConnectedGas.Exponential

/-! The ordered physical term is the product of evaluations of whole selected site tensors times one unchanged signed table reading, divided by the actual factorial. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths ConnectedGas
open GroupedPaths OccupiedCover PhysicalKeys
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

variable [Fintype Y] [LinearOrder Y] {n : ℕ} (u : Fin n → PhysicalKeys.roster A C k key s q h)
    (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
    {T J Seed : Type} (blocked : Seed → Finset T) (g : Fin n → Record T J)
    (inner rare : J → Ω → ℝ) (p : picks g)

theorem before_wick :
    part blocked g inner rare x (ordered A C k key c u x y) p =
      (∏ i, branch blocked (g i) inner rare x (p i) • c x (u i).1) *
        joint A C k key u x y / (n.factorial:ℂ) := by
  simp only [part,weight,ConnectedGas.ordered,Complex.real_smul,Complex.ofReal_prod,Finset.prod_mul_distrib]
  ring

variable {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)]
    (ok : Fin n → Prop) (hard : J → Ω → ℝ) (raw smooth : ∀ i, M i)
    (ev : ∀ i, M i →ₗ[ℝ] ℂ)

theorem evaluated_tensors
    (agree : ∀ i, remote blocked (g i) → profile (g i) inner x ≠ 0 →
      ok i ∧ (∀ j ∈ (g i).guards, hard j x = 1) ∧ raw i = smooth i)
    (read : ∀ i, ev i (protectedValue (g i) x (ok i) hard (raw i)) = c x (u i).1) :
    part blocked g inner rare x (ordered A C k key c u x y) p =
      (∏ i, ev i (tensor blocked (g i) inner rare x (ok i) hard (raw i) (smooth i) (p i))) *
         joint A C k key u x y / (n.factorial:ℂ) := by
  rw [before_wick]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [extract blocked (g i) inner rare x (ok i) hard (raw i) (smooth i) (agree i),read]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.before_wick
#print axioms XuGap.Guarded.evaluated_tensors
