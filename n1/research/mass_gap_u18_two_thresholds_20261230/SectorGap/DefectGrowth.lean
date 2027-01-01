import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar obstruction to a nonzero defect

If r is positive and rₙ ≤ aₙ² rₙ₊₁ with a summable, then rₙ
eventually exceeds every K (C n)^(2n). Only finite products
of real numbers and the Cauchy property are used.
-/

noncomputable section
open Finset Filter Topology
namespace SectorGap.Defect

theorem cut_sum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {B : ℝ}
    (hb : ∀ n, ∑ j ∈ range n, a j ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, ∀ n, ∑ j ∈ range n, a (m+j) ≤ δ := by
  have lim := (summable_of_sum_range_le ha hb).hasSum.tendsto_sum_nat
  obtain ⟨m,hm⟩ := Metric.cauchySeq_iff'.mp lim.cauchySeq δ hδ
  refine ⟨m,fun n => ?_⟩
  have b := hm (m+n) (Nat.le_add_right _ _)
  simp only [Real.dist_eq,sum_range_add,add_sub_cancel_left] at b
  exact (le_abs_self _).trans b.le

theorem product_one (n : ℕ) (b : ℕ → ℝ) (h : ∀ j, 0 ≤ b j)
    (s : ∑ j ∈ range n, b j ≤ n) :
    ∏ j ∈ range n, b j ≤ 1 := by
  calc
    _ ≤ ∏ j ∈ range n, Real.exp (b j - 1) :=
      prod_le_prod (fun j _ => h j) (fun j _ => by simpa using Real.add_one_le_exp (b j - 1))
    _ = Real.exp (∑ j ∈ range n, (b j - 1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
      exact sub_nonpos.mpr s

theorem product_half (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    {C : ℝ} (hc : 0 < C) (s : ∑ j ∈ range n, a j ≤ 1 / (4*C)) :
    (∏ j ∈ range n, a j) * (2*C*n)^n ≤ (1/2:ℝ)^n := by
  have t : ∑ j ∈ range n, (a j * (4*C*n)) ≤ (n:ℝ) := by
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ 4*C*n)).trans_eq ?_
    field_simp
  have z := product_one n _ (fun j => mul_nonneg (ha j) (by positivity : 0 ≤ 4*C*n)) t
  rw [prod_mul_distrib,prod_const,card_range] at z
  calc
    _ = ((∏ j ∈ range n, a j) * (4*C*n)^n) * (1/2:ℝ)^n := by
      rw [mul_assoc _ ((4*C*n)^n),← mul_pow,show 4*C*n*(1/2) = 2*C*n by ring]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) z

theorem product_iterate {a r : ℕ → ℝ} (step : ∀ j, r j ≤ a j ^ 2 * r (j+1)) (m n : ℕ) :
    r m ≤ (∏ j ∈ range n, a (m+j)) ^ 2 * r (m+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_pow,mul_assoc,Nat.add_succ]
    exact ih.trans (mul_le_mul_of_nonneg_left (step _) (sq_nonneg _))

theorem impossible {a r : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hr : ∀ n, 0 < r n)
    (step : ∀ j, r j ≤ a j ^ 2 * r (j+1)) {B : ℝ} (hb : ∀ n, ∑ j ∈ range n, a j ≤ B)
    {C K : ℝ} (hc : 0 < C) (hk : 0 ≤ K)
    (growth : ∀ᶠ n in atTop, r n ≤ K * (C*n)^(2*n)) : False := by
  obtain ⟨m,hm⟩ := cut_sum ha hb (show 0 < 1/(4*C) by positivity)
  have limit : Tendsto (fun n : ℕ => K * (2*C)^(2*m) * ((n:ℝ)^(2*m) * (1/4:ℝ)^n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (2*m)
        (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul (K*(2*C)^(2*m))
  apply not_le_of_gt (hr m)
  apply ge_of_tendsto limit
  have shift : Tendsto (fun n : ℕ => m+n) atTop atTop :=
    (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)
  filter_upwards [shift.eventually growth,eventually_ge_atTop m] with n g hn
  let P := ∏ j ∈ range n, a (m+j)
  have prod : P * (2*C*n)^n ≤ (1/2:ℝ)^n :=
    product_half n (fun j => a (m+j)) (fun j => ha _) hc (hm n)
  have le : C*(↑(m+n):ℝ) ≤ 2*C*n := by
    push_cast
    nlinarith [show (m:ℝ) ≤ n by exact_mod_cast hn]
  have pn : 0 ≤ P := prod_nonneg fun j _ => ha _
  calc
    _ ≤ P^2 * r (m+n) := product_iterate step m n
    _ ≤ P^2 * (K * (2*C*n)^(2*(m+n))) :=
      mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) le _) hk)) (sq_nonneg _)
    _ = K*(2*C*n)^(2*m) * (P * (2*C*n)^n)^2 := by
      rw [Nat.mul_add,pow_add,mul_pow P,pow_mul' _ 2 n]
      ring
    _ ≤ K*(2*C*n)^(2*m) * ((1/2:ℝ)^n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) prod _) (by positivity)
    _ = _ := by
      rw [← pow_mul,pow_mul' _ n 2,show (1/2:ℝ)^2=1/4 by norm_num,mul_pow (2*C)]
      ring

end SectorGap.Defect
#print axioms SectorGap.Defect.impossible
