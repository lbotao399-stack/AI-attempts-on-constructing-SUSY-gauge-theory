-- SPDX-License-Identifier: Apache-2.0
import YM.Lattice.Scale
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM Filter
open scoped Topology

private theorem exp_scale_half (S : Schedule) (s : ℕ) :
    Real.exp (-(S.scale s/2)) = (Real.sqrt (S.denominator s).val)⁻¹ := by
  have positive : 0 < ((S.denominator s).val:ℝ) := by exact_mod_cast (S.denominator s).property
  simp only [Schedule.scale,Schedule.a,inv_inv,Real.exp_neg]
  rw [← Real.log_sqrt positive.le,Real.exp_log (Real.sqrt_pos.2 positive)]

/-- Growth of the original positive-integer denominators gives a geometric
    bound starting at the actual denominator at the requested cutoff. -/
theorem inverse_sqrt_denominator_tail (S : Schedule) (s t : ℕ) :
    (Real.sqrt (S.denominator (s+t)).val)⁻¹ ≤
      (Real.sqrt (S.denominator s).val)⁻¹ * (Real.sqrt 3)⁻¹ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hl : (3:ℝ) ≤ (S.block (s+t)).val := by exact_mod_cast S.block_large (s+t)
    have price := inv_anti₀ (by positivity : 0 < Real.sqrt 3) (Real.sqrt_le_sqrt hl)
    change (Real.sqrt ((S.denominator (s+t) * S.block (s+t)).val:ℝ))⁻¹ ≤ _
    rw [PNat.mul_coe,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_inv_rev,pow_succ]
    calc
      _ ≤ (Real.sqrt 3)⁻¹ * ((Real.sqrt (S.denominator s).val)⁻¹ * (Real.sqrt 3)⁻¹ ^ t) :=
        mul_le_mul price ih (by positivity) (by positivity)
      _ = (Real.sqrt (S.denominator s).val)⁻¹ * ((Real.sqrt 3)⁻¹ ^ t * (Real.sqrt 3)⁻¹) := by ring

private theorem abs_geometric_tail {f : ℕ → ℝ} {A : ℝ}
    (price : ∀ t, |f t| ≤ A * (Real.sqrt 3)⁻¹ ^ t) :
    Summable (fun t => |f t|) ∧ (∑' t, |f t|) ≤ A / (1-(Real.sqrt 3)⁻¹) := by
  have hz : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  have hr : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have major := (summable_geometric_of_lt_one hz hr).mul_left A
  have summable := major.of_nonneg_of_le (fun t => abs_nonneg (f t)) price
  refine ⟨summable,(summable.tsum_le_tsum price major).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one hz hr,div_eq_mul_inv]

/-- The period-weighted absolute error is summable along every sequence.
    The tail estimate begins at one cutoff independent of the entire sequence. -/
theorem physical_period_weighted_tails (S : Schedule) (sample : ℕ → ℕ → ℝ) (α : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (price : ∀ᶠ s in atTop, ∀ k, |sample s k - α s| ≤
      D * (Real.exp (-(S.scale s/2)) / (S.period k).val)) :
    (∀ k : ℕ → ℕ, Summable (fun s => ((S.period (k s)).val:ℝ) * |sample s (k s)-α s|)) ∧
    ∀ᶠ s in atTop, ∀ k : ℕ → ℕ,
      (∑' t : ℕ, ((S.period (k t)).val:ℝ) * |sample (s+t) (k t)-α (s+t)|) ≤
        D / Real.sqrt (S.denominator s).val / (1-(Real.sqrt 3)⁻¹) := by
  obtain ⟨N,start⟩ := eventually_atTop.1 price
  have tail (s : ℕ) (hs : N ≤ s) (k : ℕ → ℕ) :
      Summable (fun t => ((S.period (k t)).val:ℝ) * |sample (s+t) (k t)-α (s+t)|) ∧
      (∑' t, ((S.period (k t)).val:ℝ) * |sample (s+t) (k t)-α (s+t)|) ≤
        D / Real.sqrt (S.denominator s).val / (1-(Real.sqrt 3)⁻¹) := by
    let f (t : ℕ) := ((S.period (k t)).val:ℝ) * (sample (s+t) (k t)-α (s+t))
    have absolute (t) : |f t| = ((S.period (k t)).val:ℝ) * |sample (s+t) (k t)-α (s+t)| := by
      simp only [f,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (S.period (k t)).val by positivity)]
    have bound (t : ℕ) : |f t| ≤ (D / Real.sqrt (S.denominator s).val) * (Real.sqrt 3)⁻¹ ^ t := by
      have p : 0 < ((S.period (k t)).val:ℝ) := by exact_mod_cast (S.period (k t)).property
      have h := start (s+t) (hs.trans (Nat.le_add_right ..)) (k t)
      rw [exp_scale_half,mul_div_assoc'] at h
      rw [absolute,mul_comm]
      exact ((le_div_iff₀ p).mp h).trans
        (by simpa only [div_eq_mul_inv,mul_assoc] using
          mul_le_mul_of_nonneg_left (inverse_sqrt_denominator_tail S s t) hD)
    have h := abs_geometric_tail bound
    simp only [absolute] at h
    exact h
  refine ⟨fun k => ?_,eventually_atTop.2 ⟨N,fun s hs k => (tail s hs k).2⟩⟩
  apply (summable_nat_add_iff N).mp
  simpa only [Nat.add_comm N] using (tail N le_rfl (fun t => k (N+t))).1

/-- A common physical-period floor on the tail gives the same factor in
    the unweighted absolute series, even when the period varies arbitrarily. -/
theorem physical_period_absolute_tails (S : Schedule) (sample : ℕ → ℕ → ℝ) (α : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (price : ∀ᶠ s in atTop, ∀ k, |sample s k - α s| ≤
      D * (Real.exp (-(S.scale s/2)) / (S.period k).val)) :
    (∀ k : ℕ → ℕ, Summable (fun s => |sample s (k s)-α s|)) ∧
    ∀ᶠ s in atTop, ∀ (k : ℕ → ℕ) (P : ℝ), 0 < P → (∀ t, P ≤ (S.period (k t)).val) →
      (∑' t : ℕ, |sample (s+t) (k t)-α (s+t)|) ≤
        D / Real.sqrt (S.denominator s).val / (1-(Real.sqrt 3)⁻¹) / P := by
  obtain ⟨weighted,bound⟩ := physical_period_weighted_tails S sample α hD price
  have plain (k : ℕ → ℕ) : Summable (fun s => |sample s (k s)-α s|) :=
    (weighted k).of_nonneg_of_le (fun s => abs_nonneg _) fun s =>
      le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (S.period (k s)).property)
  refine ⟨plain,?_⟩
  filter_upwards [bound] with s hs
  intro k P hP floor
  let full (u : ℕ) := k (u-s)
  have shifted (t : ℕ) : full (s+t) = k t := by simp [full]
  have w := (summable_nat_add_iff s).mpr (weighted full)
  have u := (summable_nat_add_iff s).mpr (plain full)
  simp only [Nat.add_comm _ s,shifted] at w u
  apply (le_div_iff₀ hP).mpr
  rw [mul_comm,← tsum_mul_left]
  exact ((u.mul_left P).tsum_le_tsum (fun t => mul_le_mul_of_nonneg_right (floor t)
    (abs_nonneg _)) w).trans (hs k)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.inverse_sqrt_denominator_tail
#print axioms OctoberRecovery.Stationary.physical_period_weighted_tails
#print axioms OctoberRecovery.Stationary.physical_period_absolute_tails
