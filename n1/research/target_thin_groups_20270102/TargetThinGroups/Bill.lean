import TargetThinGroups.ScalarLate

/-! One level of the scalar sum in four dimensions. Any subset of multiplicities costs at most twice the reciprocal scale. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
def bill (L D c J x y p : ℝ) (n : ℕ) :=
  x^4 * (transport D y n * load L D c x n * reserve J p)

theorem bill_le (h : prepared L D c J B x) (hl : 1 ≤ L) (hd : 0 ≤ D)
    (hj : 0 ≤ J) (hp : 0 ≤ p) (t : p ≤ B * x ^ ((1:ℝ)/40))
    (a : 1 ≤ y) (b : y ≤ x) (n : ℕ) :
    bill L D c J x y p n ≤ x⁻¹ * ((1:ℝ)/2)^n := by
  have j := scalar_weight h.1 hl hd hj hp h.2.2.2.1 (h.2.2.2.2 p t) a b n
  apply (mul_le_mul_of_nonneg_left j (show 0 ≤ x^4 by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul h.2.2.1 (pow_le_pow_left₀ screen_pos.le h.2.1 n)
    (pow_nonneg screen_pos.le _) (inv_nonneg.mpr (zero_le_one.trans h.1.1))

theorem bill_sum (h : prepared L D c J B x) (hl : 1 ≤ L) (hd : 0 ≤ D)
    (hj : 0 ≤ J) (hp : 0 ≤ p) (t : p ≤ B * x ^ ((1:ℝ)/40))
    (a : 1 ≤ y) (b : y ≤ x) (S : Finset ℕ) :
    ∑ n ∈ S, bill L D c J x y p n ≤ 2 * x⁻¹ := by
  have g := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have s := g.summable.sum_le_tsum S (fun i _ => by positivity)
  rw [g.tsum_eq] at s
  norm_num at s
  refine (sum_le_sum fun n _ => bill_le h hl hd hj hp t a b n).trans ?_
  rw [← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left s (inv_nonneg.mpr (zero_le_one.trans h.1.1))

end
end TargetThinGroups

#print axioms TargetThinGroups.bill
#print axioms TargetThinGroups.bill_le
#print axioms TargetThinGroups.bill_sum
