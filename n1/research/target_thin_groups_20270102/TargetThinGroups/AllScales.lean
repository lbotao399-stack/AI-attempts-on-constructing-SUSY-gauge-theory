import TargetThinGroups.Tail

/-! Arbitrary scale-dependent finite sets of multiplicities. No factor for their size or for the number of cutoff steps remains. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
theorem scales_sum (a : ∀ i ≥ l, prepared L D c J B (X i))
    (hl : 1 ≤ L) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (g : ∀ i ≥ l, 3 * X i ≤ X (i+1)) (e : l ≤ n)
    (h : ∀ i ∈ Ico l n, 0 ≤ p₀ i ∧ p₀ i ≤ B * (X i) ^ ((1:ℝ)/40))
    (Y : ℕ → ℝ) (m : ∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ X i) (S : ℕ → Finset ℕ) :
    ∑ i ∈ Ico l n, ∑ j ∈ S i, bill L D c J (X i) (Y i) (p₀ i) j ≤
      3 * (X l)⁻¹ := by
  have j := inverse_tail (zero_lt_one.trans_le (a l le_rfl).1.1) g n e
  have z := inv_nonneg.mpr (zero_le_one.trans (a n e).1.1)
  apply le_trans _ (show (∑ i ∈ Ico l n, 2 * (X i)⁻¹) ≤ 3 * (X l)⁻¹ by linarith)
  apply sum_le_sum
  intro i hi
  exact bill_sum (a i (mem_Ico.mp hi).1) hl hd hj (h i hi).1 (h i hi).2
    (m i hi).1 (m i hi).2 _

end
end TargetThinGroups

#print axioms TargetThinGroups.scales_sum
