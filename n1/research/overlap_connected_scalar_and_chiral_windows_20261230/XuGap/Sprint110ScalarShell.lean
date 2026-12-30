import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A spatial sum over a full roster at fixed order. The follower count
allows five independent three-dimensional translations. Powers of the
twentieth root r of the mesh ratio keep the varying schedule explicit. -/
noncomputable section
namespace XuGap.Sprint110
open Finset Real

theorem cover_twenty (n : ℕ) :
    (1 + (n : ℝ)) ^ 20 * exp ((n : ℝ) / 2) * exp (-(2 * n))
      ≤ 20 ^ 20 * exp (-(1/2)) ^ n := by
  have h : 1 + (n : ℝ) ≤ 20 * exp (n / 20) := by
    linarith [add_one_le_exp ((n : ℝ) / 20)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h 20) (exp_nonneg _)) (exp_nonneg _)).trans_eq ?_
  rw [mul_pow, mul_assoc, mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The four powers count integration roots for the one fixed external
profile. A nonzero coefficient joins separated supports, so its cover
can pay the nineteenth power. The spatial weight uses half a cover. -/
theorem weighted_shell {ι : Type*} (X : Finset ι) (n : ℕ)
    (a ρ : ι → ℝ) {A D F r : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr : 0 < r)
    (hc : ((X.filter (fun x => a x ≠ 0)).card : ℝ) ≤ F * (1 + (n : ℝ)) ^ 15)
    (h : ∀ x ∈ X, a x ≠ 0 →
      a x ≤ A * r * (1 + (n : ℝ)) ^ 4 * exp (-(2 * n)) ∧
      r ^ 19 ≤ D * (1 + (n : ℝ)) ∧ ρ x ≤ n) :
    ∑ x ∈ X, exp (ρ x / 2) * a x ≤
      F * A * D * 20 ^ 20 * (r ^ 18)⁻¹ * exp (-(1/2)) ^ n := by
  let Y := X.filter (fun x => a x ≠ 0)
  have hy : ∑ x ∈ X, exp (ρ x / 2) * a x = ∑ x ∈ Y, exp (ρ x / 2) * a x := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    have hz : a x = 0 := by_contra fun ha => hn (mem_filter.mpr ⟨hx, ha⟩)
    rw [hz, mul_zero]
  let b := A * D * (1 + (n : ℝ)) ^ 5 * exp ((n : ℝ) / 2) * exp (-(2 * n)) * (r ^ 18)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : ∀ x ∈ Y, exp (ρ x / 2) * a x ≤ b := by
    intro x hx
    obtain ⟨hx',ha⟩ := mem_filter.mp hx
    obtain ⟨he,hg,hw⟩ := h x hx' ha
    have h1 : r ≤ D * (1 + (n : ℝ)) * (r ^ 18)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_succ']
      exact hg
    calc
      _ ≤ exp ((n : ℝ) / 2) * (A * r * (1 + (n : ℝ)) ^ 4 * exp (-(2 * n))) :=
        (mul_le_mul_of_nonneg_left he (exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
      _ ≤ exp ((n : ℝ) / 2) *
          (A * (D * (1 + (n : ℝ)) * (r ^ 18)⁻¹) * (1 + (n : ℝ)) ^ 4 * exp (-(2 * n))) := by
        gcongr
      _ = b := by unfold b; ring
  rw [hy]
  calc
    _ ≤ ∑ _x ∈ Y, b := sum_le_sum ht
    _ = (Y.card : ℝ) * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ F * (1 + (n : ℝ)) ^ 15 * b := mul_le_mul_of_nonneg_right hc hb
    _ = F * A * D * (r ^ 18)⁻¹ *
        ((1 + (n : ℝ)) ^ 20 * exp ((n : ℝ) / 2) * exp (-(2 * n))) := by
      unfold b
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cover_twenty n)
      (by positivity : 0 ≤ F * A * D * (r ^ 18)⁻¹)).trans_eq (by ring)

theorem scalar_levels (bill : ℕ → ℕ → ℝ) (t N : ℕ) {q K : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hK : 0 ≤ K)
    (h : ∀ s ∈ Ico t N, ∀ n : ℕ,
      0 ≤ bill s n ∧ bill s n ≤ K * q ^ s * exp (-(1/2)) ^ n) :
    (∀ s ∈ Ico t N, Summable (bill s)) ∧
    ∑ s ∈ Ico t N, ∑' n, bill s n ≤
      K * (1 - exp (-(1/2)))⁻¹ * (q ^ t / (1-q)) := by
  have he : exp (-(1/2)) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hu := hasSum_geometric_of_lt_one (exp_nonneg _) he
  have hm : ∀ s ∈ Ico t N, Summable (bill s) := by
    intro s hs
    exact Summable.of_nonneg_of_le (fun n => (h s hs n).1) (fun n => (h s hs n).2)
      (hu.mul_left (K * q ^ s)).summable
  refine ⟨hm, ?_⟩
  calc
    _ ≤ ∑ s ∈ Ico t N, K * (1 - exp (-(1/2)))⁻¹ * q ^ s := by
      apply sum_le_sum
      intro s hs
      have hv := hu.mul_left (K * q ^ s)
      apply ((hm s hs).tsum_le_tsum (fun n => (h s hs n).2) hv.summable).trans_eq
      rw [hv.tsum_eq]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq hq')
        (mul_nonneg hK (inv_nonneg.mpr (sub_nonneg.mpr he.le)))

end XuGap.Sprint110

#print axioms XuGap.Sprint110.cover_twenty
#print axioms XuGap.Sprint110.weighted_shell
#print axioms XuGap.Sprint110.scalar_levels
