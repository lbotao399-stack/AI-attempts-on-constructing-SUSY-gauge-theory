import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset
variable {ι : Type*}

/-- One failed test may have to pay for all refined boxes and for
    several local directions. The price is incurred once per scale. -/
theorem layer (A B p n k : ℕ) (C L f : ℝ)
    (hL : 1 ≤ L) (hf : 0 ≤ f) (hC : 0 ≤ C) (hn : n ≤ p)
    (hk : k ≤ B) (h : C * L ^ (A+4*p+B) * f ≤ 1) :
    C * L ^ (A+4*n+k) * f ≤ 1 := by
  have hle := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hn) A) hk
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hle) hC) hf).trans h

/-- Only the finitely many successful releases can skip a penalty. -/
theorem skipped (I S : Finset ι) (p : ℕ) (c : ℝ) (price : ι → ℝ)
    (bound : S.card ≤ p) (hc : 1 ≤ c) (hp : ∀ i ∈ I, 0 ≤ price i)
    (good : ∀ i ∈ I, i ∉ S → price i ≤ 1)
    (skip : ∀ i ∈ I, i ∈ S → price i ≤ c) :
    ∏ i ∈ I, price i ≤ c ^ p := by
  classical
  have hc' := zero_le_one.trans hc
  rw [← prod_inter_mul_prod_diff I S]
  calc
    _ ≤ (∏ _ ∈ I ∩ S, c) * (∏ _ ∈ I \ S, (1:ℝ)) := by
        apply mul_le_mul
        · exact prod_le_prod (fun i hi => hp i (mem_inter.mp hi).1)
            (fun i hi => skip i (mem_inter.mp hi).1 (mem_inter.mp hi).2)
        · exact prod_le_prod (fun i hi => hp i (mem_sdiff.mp hi).1)
            (fun i hi => good i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
        · exact prod_nonneg (fun i hi => hp i (mem_sdiff.mp hi).1)
        · exact prod_nonneg (fun _ _ => hc')
    _ ≤ _ := by
        rw [prod_const, prod_const_one, mul_one]
        exact pow_le_pow_right₀ hc ((card_le_card inter_subset_right).trans bound)

/-- Mixed scalars may have a large unextracted lower part. Keep this
    term explicit in the same budget as the regular actions. -/
theorem cut_norm {E : Type*} [NormedAddCommGroup E]
    (W L Δ : E) {r b z : ℝ} (h₁ : ‖W‖ ≤ r) (h₂ : ‖L‖ ≤ b)
    (h₃ : ‖Δ‖ ≤ z) : ‖W - L + Δ‖ ≤ r+b+z := by
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem single_step (C L : ℝ) (h : 0 < L) (inc : C * L ≤ L ^ 2) :
    C ≤ L := by
  rw [sq] at inc
  exact le_of_mul_le_mul_right inc h

/-- Total, as opposed to per-site, one-direction exponents. -/
theorem odd_gain (x b : ℝ) (hb : b ≤ x/10) :
    b - 7/2*x ≤ -(17/5)*x := by linarith

theorem even_gain (x b : ℝ) (hb : b ≤ x/5) :
    b - 3*x ≤ -(14/5)*x := by linarith

#print axioms Overlap.CoincidentSource.layer
#print axioms Overlap.CoincidentSource.skipped
#print axioms Overlap.CoincidentSource.cut_norm
#print axioms Overlap.CoincidentSource.single_step
#print axioms Overlap.CoincidentSource.odd_gain
#print axioms Overlap.CoincidentSource.even_gain

end Overlap.CoincidentSource
