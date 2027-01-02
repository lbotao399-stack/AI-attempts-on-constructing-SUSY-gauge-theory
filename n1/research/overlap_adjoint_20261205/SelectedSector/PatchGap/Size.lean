import PatchGap.Telescoping

/-! A single length ceiling controls every marked pair or connector path. The price is independent of the period, with no assumption on links outside the indicated set. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {D H δ : ℝ} {N : ℕ}

def price (N : ℕ) := (N:ℝ)*unitCost^N*flipCost

theorem unit_large : 1 ≤ unitCost := by unfold unitCost; linarith [basis_nn]
theorem unit_pos (N : ℕ) : 0 < unitCost ^ N :=
  pow_pos (lt_of_lt_of_le zero_lt_one unit_large) _
theorem price_nn (N : ℕ) : 0 ≤ price N :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (unit_pos _).le) (zero_le_one.trans flip_le)

def closeOn (V : Config n) (u : Finset (Link n)) (δ : ℝ) :=
  ∀ e ∈ u, ‖fundamental (V e)-1‖ ≤ δ

structure Size {E : Type} [NormedAddCommGroup E] (H D : ℝ) (X d v : E) : Prop where
  base : ‖X‖ ≤ D
  speed : ‖d‖ ≤ H
  error : ‖d-v‖ ≤ D

theorem size_word {V : Config n} {u : Finset (Link n)} {p : List (Link n × Bool)}
    (h : closeOn V u δ) (a : possible p ⊆ u) (l : p.length ≤ N)
    (hd : 0 ≤ δ) (s : flipCost*δ ≤ 1) (z : Coordinate n) :
    Size (unitCost^N) (price N*δ) (word V p-1) (linear V z p) (linear 1 z p) := by
  have b : Weak V p δ := fun e he => h _ (a (List.mem_toFinset.mpr (List.mem_map_of_mem he)))
  have f : unitCost^p.length ≤ unitCost^N := pow_le_pow_right₀ unit_large l
  have r : p.length*unitCost^p.length*(flipCost*δ) ≤ price N*δ := by
    rw [price,mul_assoc _ flipCost]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr l) f (unit_pos _).le (Nat.cast_nonneg _))
      (mul_nonneg (zero_le_one.trans flip_le) hd)
  exact ⟨(value_close b s z).trans r,
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((comparison b s z).size.trans f),
    (derivative_close b s z).trans r⟩

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.price
#print axioms XuGap.PatchGap.unit_large
#print axioms XuGap.PatchGap.unit_pos
#print axioms XuGap.PatchGap.price_nn
#print axioms XuGap.PatchGap.closeOn
#print axioms XuGap.PatchGap.Size
#print axioms XuGap.PatchGap.size_word
