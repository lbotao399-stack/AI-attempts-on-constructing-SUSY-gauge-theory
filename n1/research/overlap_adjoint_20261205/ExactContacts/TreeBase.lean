import ExactContacts.RunningScale

/-!
# A common exponential scale for the marked and empty estimates
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {β C ρ c : ℝ}

theorem running_gauge (h : β ≤ (n:ℝ)^2) (a : 0 ≤ C) (b : 0 ≤ ρ) :
    Real.exp β^(6*n^4) * (Real.exp (-((C+4*ρ)^2/2))*capPrice)^(6*n^4) ≤
      gaugeFloor n β (C+4*ρ*n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have w := zero_lt_one.trans_le hn
  rw [gaugeFloor,←mul_pow,←mul_assoc,←Real.exp_add]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le cap_positive.le)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) cap_positive.le) _
  have h₀ : (C+4*ρ*n)*(n:ℝ)⁻¹^2 ≤ (C+4*ρ)/(n:ℝ) := by
    rw [inv_pow,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) w,sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hn a]) w.le
  have t := mul_le_mul h (pow_le_pow_left₀ (by positivity) h₀ 2) (sq_nonneg _) (by positivity)
  rw [←mul_pow,mul_div_cancel₀ _ w.ne'] at t
  linarith only [t]

theorem haar_base {M : ℕ} (m : 0 < M) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∀ [NeZero n],
    (d*(n:ℝ)⁻¹^9)^(n^4) ≤ linkFraction ((M:ℝ)⁻¹/n)^(3*n^4+1) := by
  let A := (1/5832:ℝ)*(M:ℝ)⁻¹^3
  have h : 0 < A := by unfold A; positivity
  refine ⟨(min 1 A*(1/2)^3)*A^3,by positivity,fun n _ => ?_⟩
  have q := inverse_lower (n:=n) m
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) q _)
  rw [mul_assoc _ (A^3),mul_pow (min 1 A * _),pow_succ' _ (3*n^4),pow_mul _ 3]
  rw [show ((1/5832:ℝ)*(M:ℝ)⁻¹^3*(n:ℝ)⁻¹^3)^3 = A^3*(n:ℝ)⁻¹^9 by unfold A; ring]
  exact mul_le_mul_of_nonneg_right (absorb_cube h) (by positivity)

theorem sparse_power (p : 0 < c) (k l : ℕ) :
    (min 1 c)^k ≤ c^(k-l) := by
  exact (pow_le_pow_of_le_one (le_min zero_le_one p.le) (min_le_left _ _)
    (Nat.sub_le k l)).trans (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _)

theorem marked_base (p : PatchChoice) {M : ℕ} (m : 0 < M) {R : ℝ} (r : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ β : ℝ, 0 ≤ β → β ≤ (n:ℝ)^2 →
      Real.exp β^(6*n^4) * (d*(n:ℝ)⁻¹^9)^(n^4) ≤
        linkFraction ((M:ℝ)⁻¹/n)^(3*n^4+1) *
        (gaugeFloor n β (chartPrice p.s+4*(M:ℝ)⁻¹*n) *
         ((2*complementCost p.D p.s)⁻¹^(6*n^4-4) * (R/2))) := by
  obtain ⟨d,h,t⟩ := haar_base m
  let L := Real.exp (-((chartPrice p.s+4*(M:ℝ)⁻¹)^2/2))*capPrice
  let D := (2*complementCost p.D p.s)⁻¹
  have y : 0 < L := mul_pos (Real.exp_pos _) cap_positive
  have z : 0 < D := by
    have := complementCost_pos p.p.le p.s
    unfold D
    positivity
  refine ⟨d * L^6 * ((min 1 D)^6 * min 1 (R/2)),by positivity,fun n _ β _ v => ?_⟩
  have w := running_gauge v (chart_positive p.s).le
    (show 0 ≤ (M:ℝ)⁻¹ by positivity)
  have a := mul_le_mul (sparse_power z (6*n^4) 4)
    (power_constant (half_pos r) (pow_pos (NeZero.pos n) 4)) (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul (t n) (mul_le_mul w a (by positivity)
    (gaugeFloor_pos _ _ _).le) ?_ (pow_nonneg (link_nonneg _) _))
  · change _ ≤ _ * (Real.exp β^(6*n^4) * L^(6*n^4) * _)
    simp only [mul_pow,←pow_mul]
    exact le_of_eq (by ring)
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg y.le _)) (by positivity)

end ExactContacts.Marked
