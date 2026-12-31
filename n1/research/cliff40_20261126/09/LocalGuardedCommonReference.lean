import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace LocalGuardedCommonReference

/-- Scalar tail estimate after actual locality forces each changed label
to have at least distance/cover-width cost. -/
theorem locality_tail {ι : Type*} (S : Finset ι)
    (a c : ι → ℝ) (w D H : ℝ)
    (hw : 0 ≤ w) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hc : ∀ i ∈ S, D ≤ c i)
    (hH : ∑ i ∈ S, a i * Real.exp (w*c i) ≤ H) :
    ∑ i ∈ S, a i ≤ H*Real.exp (-w*D) := by
  calc
    ∑ i ∈ S, a i ≤ ∑ i ∈ S, (a i * Real.exp (w*c i))*Real.exp (-w*D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc, ← Real.exp_add]
      have hh : 0 ≤ w*c i + -w*D := by
        nlinarith only [mul_nonneg hw (sub_nonneg.mpr (hc i hi))]
      have he : 1 ≤ Real.exp (w*c i + -w*D) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hh
      simpa using (mul_le_mul_of_nonneg_left he (ha i hi))
    _ = (∑ i ∈ S, a i * Real.exp (w*c i))*Real.exp (-w*D) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le

/-- A fixed positive remote response cannot satisfy the exponentially small
tail once the separation exceeds the explicit elementary threshold. -/
theorem remote_response_impossible (c H x : ℝ) (hc : 0 < c)
    (hx : H < c*(1+x))
    (hbound : c ≤ H*Real.exp (-x)) : False := by
  have h1 : c * Real.exp x ≤ H := by
    have hm := mul_le_mul_of_nonneg_right hbound (Real.exp_pos x).le
    rw [mul_assoc, ← Real.exp_add] at hm
    simpa using hm
  have h2 : c*(1+x) ≤ c*Real.exp x :=
    mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp x) hc.le
  linarith

/-- A smooth plateau bounded by one never increases an absolute value price. -/
theorem plateau_price (g a A : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (ha : |a| ≤ A) : |g*a| ≤ A := by
  rw [abs_mul, abs_of_nonneg hg]
  have hh : g * |a| ≤ |a| := by simpa using (mul_le_mul_of_nonneg_right hg1 (abs_nonneg a))
  exact hh.trans ha

/-- The two small unnormalized curvature factors pay the Laurent pole. -/
theorem leading_payment (ε b c M N : ℝ) (he : 0 < ε)
    (hb : |b| ≤ ε*M) (hc : |c| ≤ ε*N) (hM : 0 ≤ M) :
    |b*c|/ε^2 ≤ M*N := by
  apply (div_le_iff₀ (sq_pos_of_pos he)).2
  rw [abs_mul]
  calc
    |b| * |c| ≤ (ε*M)*(ε*N) :=
      mul_le_mul hb hc (abs_nonneg c) (mul_nonneg he.le hM)
    _ = M*N*ε^2 := by ring

#print axioms locality_tail
#print axioms remote_response_impossible
#print axioms plateau_price
#print axioms leading_payment
end LocalGuardedCommonReference

