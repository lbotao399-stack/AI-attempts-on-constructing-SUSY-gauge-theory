import XuGap.FilledScale
import XuGap.FilledFibres

/-!
# One-group scalar remainders

Use one summable estimate per group and label set, after the
prescribed subtraction. For a singleton with terminal level zero
there is no remainder. A nonzero pending scalar at a positive
terminal level must be charged separately.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι J : Type}

def remainderFactor : ℝ := (1 - exp (-((9/10)*log 3)))⁻¹

theorem remainderFactor_pos : 0 < remainderFactor := by
  have hp : 0 < (9/10) * log 3 := mul_pos (by norm_num) (log_pos (by norm_num))
  exact inv_pos.mpr (sub_pos.mpr <| exp_lt_one_iff.mpr <| neg_lt_zero.mpr hp)

theorem level_sum (S : Scale) (s : Finset ι) (l : ι → ℕ) (w : ι → ℝ) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ j ∈ s.image l,
      ∑ i ∈ s with l i = j, w i ≤ C * exp (-(9/10) * S.d j)) :
    ∑ i ∈ s, w i ≤ C * remainderFactor := by
  have hp : 0 < (9/10) * log 3 := mul_pos (by norm_num) (log_pos (by norm_num))
  refine (sum_fibres s l w _ h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_decay (s.image l) hp) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [S.lower j])) hc

theorem weighted_zero {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (x : Entry Λ) :
    price r 0 x ≤ x.cost := by
  refine (price_mono hr hu le_rfl x).trans_eq ?_
  simp [price]

theorem remainder_sum [DecidableEq J] (S : Scale) (s : Finset ι)
    (key : ι → J) (l : ι → ℕ) (x : ι → Entry Λ) {r C G : ℝ} {cells : ℕ}
    (hr : 0 ≤ r) (hu : r ≤ 1) (hc : 0 ≤ C)
    (hn : ((s.image key).card:ℝ) ≤ cells * G)
    (h : ∀ a ∈ s.image key, ∀ j : ℕ,
      ∑ i ∈ (s.filter fun i => key i = a) with l i = j, (x i).cost ≤
        C * exp (-(9/10) * S.d j)) :
    ∑ i ∈ s, price r 0 (x i) ≤ cells * (G * (C * remainderFactor)) := by
  refine (Finset.sum_le_sum fun i _ => weighted_zero hr hu (x i)).trans ?_
  rw [← mul_assoc (cells:ℝ) G]
  exact fibres_const s key _ (mul_nonneg hc remainderFactor_pos.le) hn fun a ha =>
    level_sum S _ l _ hc (fun j _ => h a ha j)

#print axioms XuGap.Filled.remainderFactor
#print axioms XuGap.Filled.remainderFactor_pos
#print axioms XuGap.Filled.level_sum
#print axioms XuGap.Filled.weighted_zero
#print axioms XuGap.Filled.remainder_sum

end XuGap.Filled
