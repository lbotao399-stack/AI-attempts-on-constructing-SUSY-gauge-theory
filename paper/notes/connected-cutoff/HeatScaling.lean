import LocalTrace
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Step 05. Logarithmic heat time and range on any growing lattice

The sum of strictly local diagonals stays in the gauge action. Only the
error between that sum (including its universal scalar) and the logarithm
of the heat weight tends to zero. No limit of the marked fit is assumed.
-/

namespace Paper.Reflection
open Filter Matrix YM.CF
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] YM.CF.opCStarAlgebra

private lemma heat_pow {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(8 * Real.log x) * Real.sqrt (1/2)) ≤ (x^5)⁻¹ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hg : (5:ℝ)/8 ≤ Real.sqrt (1/2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ Real.exp (-((5:ℕ) * Real.log x)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hg (Real.log_nonneg hx)]
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

private lemma local_pow {x : ℝ} (hx : 1 ≤ x) :
    rho ^ ⌈3072 * Real.log x⌉₊ ≤ (x^6)⁻¹ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hh : rho ≤ Real.exp (-(1/512:ℝ)) := by
    exact le_trans (by norm_num [rho]) (Real.add_one_le_exp (-(1/512:ℝ)))
  calc
    _ ≤ Real.exp (-(1/512:ℝ)) ^ ⌈3072 * Real.log x⌉₊ :=
      pow_le_pow_left₀ rho_pos.le hh _
    _ ≤ Real.exp (-((6:ℕ) * Real.log x)) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      linarith only [Nat.le_ceil (3072 * Real.log x)]
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

/-- Absolute error for the whole volume, including all sites, spins and
colors. The right side is independent of the links and the cut. -/
theorem logarithmic_heat_bound {N : ℕ+} (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) :
    let A := hermitianWilson cut (fermionLinks U)
    let u := 8 * Real.log (N.val:ℝ)
    let k := ⌈3072 * Real.log (N.val:ℝ)⌉₊
    |(Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (localTraceMatrix A k)).re - 6 * (N.val:ℝ)^4 * Real.log 2)| ≤
        196614 / (N.val:ℝ) := by
  intro A u k
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hp : 0 < (N.val:ℝ) := zero_lt_one.trans_le hx
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Real.log_nonneg hx)
  have hux : u ≤ 8 * (N.val:ℝ) := by
    unfold u
    linarith only [Real.log_le_sub_one_of_pos hp]
  refine (local_log_weight_error cut U h hu k).trans ?_
  calc
    _ ≤ 6 * (N.val:ℝ)^4 * (((N.val:ℝ)^5)⁻¹ +
        4096 * (8 * (N.val:ℝ)) * ((N.val:ℝ)^6)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (heat_pow hx) (mul_le_mul (mul_le_mul_of_nonneg_left hux (by norm_num))
        (local_pow hx) (pow_nonneg rho_pos.le _) (by positivity))
    _ = _ := by field_simp; ring

/-- The actual difference of total log weights tends to zero, for every
sequence of admissible link fields. The locality radius in physical period
units tends to zero along that very same sequence. -/
theorem logarithmic_heat_limit (N : ℕ → ℕ+) (hN : Tendsto (fun n => (N n).val) atTop atTop)
    (cut : ∀ n, Lattice (N n)) (U : ∀ n, GaugeField (N n*2))
    (h : ∀ n, Regular (fermionLinks (U n))) :
    Tendsto (fun n =>
      let A := hermitianWilson (cut n) (fermionLinks (U n))
      let u := 8 * Real.log ((N n).val:ℝ)
      let k := ⌈3072 * Real.log ((N n).val:ℝ)⌉₊
      (Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
        (u / 4 * (Matrix.trace (localTraceMatrix A k)).re -
          6 * ((N n).val:ℝ)^4 * Real.log 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => ((2 + ⌈3072 * Real.log ((N n).val:ℝ)⌉₊ * 2 : ℕ) : ℝ) /
      ((N n).val:ℝ)) atTop (𝓝 0) := by
  let x := fun n => ((N n).val:ℝ)
  have ht : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (196614:ℝ))).div_atTop ht) (fun n => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [Real.norm_eq_abs]
    exact logarithmic_heat_bound (cut n) (U n) (h n)
  · have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hb : Tendsto (fun n => 4 / x n + 6144 * (Real.log (x n) / x n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := (4:ℝ))).div_atTop ht).add ((hlog.comp ht).const_mul 6144)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => by positivity) ?_
    intro n
    have hx : 1 ≤ x n := by unfold x; exact_mod_cast (N n).pos
    have hp := zero_lt_one.trans_le hx
    have hk := Nat.ceil_lt_add_one (show 0 ≤ 3072 * Real.log (x n) from
      mul_nonneg (by norm_num) (Real.log_nonneg hx))
    dsimp only
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    dsimp [x] at *
    linarith only [hk]

end Paper.Reflection
