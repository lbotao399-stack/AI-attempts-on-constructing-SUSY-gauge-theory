import XuGap.WardResolventPhysical
import XuGap.WardResolventCeiling

/-!
# Quadratic pressure on both sides of the physical response

The explicit toll accounts for every unit or near-unit slot.
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

def cost (N : ℕ) (t : ℝ) :=
  Real.exp ((N:ℝ) * toll 1 t / 8)

theorem cost_pos (N : ℕ) (t : ℝ) : 0 < cost N t := Real.exp_pos _

theorem cost_power (N : ℕ) (t : ℝ) :
    (1+toll 1 t)^N ≤ cost N t ^ 8 := by
  rw [cost,← Real.exp_nat_mul,show (8:ℕ) * ((N:ℝ)*toll 1 t/8) =
    (N:ℝ)*toll 1 t by push_cast;ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (toll_nonneg _ _))
    (by rw [add_comm]; exact Real.add_one_le_exp _) _

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (t : ℝ)

theorem tangent_bounds (ht : 0 < t) (hu : ∀ i, levels A i ≤ 1) :
    pressure A 2 (bottom 1 t) ≤ cost (Fintype.card I) t * tangent A t ∧
    tangent A t ≤ pressure A 2 (top t) := by
  let f := fun i => compensated 1 (levels A i) (rising (mix t) (levels A i))
  have h (i : I) : band A 2 (bottom 1 t) i ≤ (1+toll 1 t) * f i ∧
      f i ≤ band A 2 (top t) i := scalar_physical 1 ht (levels_nonneg A i) (hu i)
  have hf (i : I) : 0 ≤ f i :=
    (mul_nonneg_iff_of_pos_left
      (add_pos_of_pos_of_nonneg zero_lt_one (toll_nonneg 1 t))).mp
      ((band_nonneg _ _ _ _).trans (h i).1)
  have k : 4*2 ≠ 0 := by decide
  constructor
  · apply le_of_pow_le_pow_left₀ k (mul_nonneg (cost_pos _ _).le (tangent_nn _ _))
    rw [pressure_pow A (by decide : 0 < 2), mul_pow, show 4*2 = (8:ℕ) by decide,
      tangent_power A t ht]
    have hk := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => band_nonneg A 2 (bottom 1 t) i) (fun i _ => (h i).1)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (cost_power _ _) (Finset.prod_nonneg fun i _ => hf i))
  · apply le_of_pow_le_pow_left₀ k (pressure_nonneg _ _ _)
    rw [pressure_pow A (by decide : 0 < 2), show 4*2 = (8:ℕ) by decide, tangent_power A t ht]
    exact Finset.prod_le_prod (fun i _ => hf i) (fun i _ => (h i).2)

#print axioms XuGap.WardResolvent.cost
#print axioms XuGap.WardResolvent.cost_pos
#print axioms XuGap.WardResolvent.cost_power
#print axioms XuGap.WardResolvent.tangent_bounds

end XuGap.WardResolvent
