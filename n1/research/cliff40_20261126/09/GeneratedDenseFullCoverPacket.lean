import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GeneratedDenseFullCoverPacket

open scoped BigOperators

theorem truncated_geometric (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    (∑ i ∈ Finset.range (d+1), x^i) ≤ (1+x)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    have hh := mul_le_mul_of_nonneg_right ih hx
    have hj : 1 ≤ (1+x)^d := one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+x)
    nlinarith

theorem coefficient_projection {ι : Type*} (s t : Finset ι) (a : ι → ℝ)
    (h : s ⊆ t) (ha : ∀ i ∈ t, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => ha i hi)

theorem positive_average_bound {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (b : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, |a i| ≤ b)
    (hn : ∑ i ∈ s, p i = 1) : |∑ i ∈ s, p i*a i| ≤ b := by
  calc
    _ ≤ ∑ i ∈ s, |p i*a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, p i*|a i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hp i hi)]
    _ ≤ ∑ i ∈ s, p i*b := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hp i hi)
    _ = b := by rw [← Finset.sum_mul, hn, one_mul]

theorem dense_volume_fee (N shares v c : ℝ)
    (h : N ≤ v*shares) (hc : 0 ≤ c) :
    c*N≤(c*v)*shares := by
  have hh := mul_le_mul_of_nonneg_left h hc
  linarith only [show c*N ≤ c*(v*shares) from hh,show c*(v*shares)=(c*v)*shares by ring]

theorem packet_spend (cap spend gain extra shares : ℝ) :
    (cap*Real.exp ((spend-gain)*shares))*Real.exp (extra*shares)
      =cap*Real.exp ((spend+extra-gain)*shares) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem same_reference_ratio (p r z : ℝ) (hp : 0 < p) (h : z=p*r) :
    z/p=r := by
  rw [h, mul_comm p r, mul_div_cancel_right₀ _ hp.ne']

#print axioms truncated_geometric
#print axioms coefficient_projection
#print axioms positive_average_bound
#print axioms dense_volume_fee
#print axioms packet_spend
#print axioms same_reference_ratio
end GeneratedDenseFullCoverPacket
