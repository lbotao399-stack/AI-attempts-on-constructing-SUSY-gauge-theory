import XuGap.FilledAccount
import XuGap.FilledPacking

/-!
# A single exponential base for the full filled coefficient

The estimate precedes division by the vacuum. It holds for each
choice of reference arguments, including an additional nonnegative
factor for any observations at the fixed terminal level.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {S : Scale} {B : Data} (P : Plan S B)
    {cells k : ℕ} {X Y : ℝ}

theorem Plan.extract (hk : k ≤ B.k * cells) (hx : 0 ≤ X)
    (h : P.r ^ k * X ≤ (Y * exp (cells * B.u)) * exp (cells * P.cost)) :
    X ≤ Y * P.base ^ cells := by
  have he : (Y * exp (cells * B.u)) * exp (cells * P.cost) =
      Y * exp (B.u + P.cost) ^ cells := by
    rw [mul_assoc, ← exp_add, ← mul_add, exp_nat_mul]
  rw [Plan.base, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (pow_pos P.r_pos _) _),
    ← pow_mul, mul_comm X]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one P.r_pos.le P.r_unit hk) hx).trans ?_
  exact h.trans_eq he

variable {Λ ι W : Type} [DecidableEq Λ] [DecidableEq ι] [NormedAddCommGroup W]
    {P} {N : ℕ} {s : Finset ι} {x : ι → Entry Λ}
    {D : ℕ → Sheet Λ} {v : Finset ι → W}

theorem Account.filled (A : Account P D N cells s x)
    (h : Inputs S P.O D N B.G B.C) (ht : B.t ≤ N) (hk : k ≤ B.k * cells)
    (hY : 0 ≤ Y) (hv : Terms s x k (Y * exp (cells * B.u)) v) :
    ‖∑ a ∈ s.powerset, v a‖ ≤ Y * P.base ^ cells := by
  have hy := mul_nonneg hY (exp_pos (cells * B.u)).le
  exact P.extract hk (norm_nonneg _) <| (hv.packing P.r_pos.le hy).trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr <| A.total h ht) hy

#print axioms XuGap.Filled.Plan.extract
#print axioms XuGap.Filled.Account.filled

end XuGap.Filled
