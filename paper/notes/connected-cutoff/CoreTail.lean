import HiddenFlow

/-! # Tail of a six-face star at the exact flow radius

Every fixed power of the inverse coupling can be absorbed uniformly
for all Wilson coefficients above half the inverse coupling.
-/
set_option autoImplicit false
namespace Paper.Occupied
open Filter ConnectedCutoff
open scoped Topology

theorem core_radius_log_sq :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ x * scaleRadius x ^ 2 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with x hx h
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hll : 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hl).mpr h
  have he : Real.log x ≤ Real.exp (Real.log (Real.log x) ^ 2) := by
    refine (Real.exp_log hl).symm.trans_le (Real.exp_monotone ?_)
    exact le_self_pow₀ hll (by decide : (2 : ℕ) ≠ 0)
  rw [← hidden_temp hp.le, YM.Pressure.temp, mul_pow, inv_pow, Real.sq_sqrt hp.le,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  exact pow_le_pow_left₀ hl.le he 2

/-- A uniform bound with any prescribed polynomial decay exponent. -/
theorem core_tail_uniform (K D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, x/2 ≤ b →
      0 ≤ Real.rpow x K * Real.exp (-3 * b * scaleRadius x ^ 2) ∧
      Real.rpow x K * Real.exp (-3 * b * scaleRadius x ^ 2) ≤ Real.rpow x (-D) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), core_radius_log_sq,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K + D))] with x hx hs hlog
  intro b hb
  have hp := zero_lt_one.trans hx
  have h : (K+D) * Real.log x ≤ 3*b * scaleRadius x ^ 2 := by
    calc
      _ ≤ Real.log x * Real.log x :=
        mul_le_mul_of_nonneg_right hlog (Real.log_pos hx).le
      _ = Real.log x ^ 2 := (sq _).symm
      _ ≤ x * scaleRadius x ^ 2 := hs
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp,hb]) (sq_nonneg _)
  change 0 ≤ x ^ K * Real.exp (-3 * b * scaleRadius x ^ 2) ∧
    x ^ K * Real.exp (-3 * b * scaleRadius x ^ 2) ≤ x ^ (-D)
  rw [Real.rpow_def_of_pos hp K, Real.rpow_def_of_pos hp (-D), ← Real.exp_add]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith only [h])⟩

theorem core_tail_tendsto_filter {ι : Type*} {l : Filter ι} {x β : ι → ℝ}
    (K : ℝ) (hx : Tendsto x l atTop) (hβ : ∀ᶠ j in l, x j / 2 ≤ β j) :
    Tendsto (fun j => Real.rpow (x j) K * Real.exp (-3 * β j * scaleRadius (x j) ^ 2))
      l (𝓝 0) := by
  have h := (hx.eventually (core_tail_uniform K 1)).and hβ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).comp hx)
    (h.mono fun j hj => (hj.1 (β j) hj.2).1)
    (h.mono fun j hj => (hj.1 (β j) hj.2).2)

theorem core_tail_tendsto (K : ℝ) (β : ℝ → ℝ) (hβ : ∀ᶠ x in atTop, x / 2 ≤ β x) :
    Tendsto (fun x => Real.rpow x K * Real.exp (-3 * β x * scaleRadius x ^ 2))
      atTop (𝓝 0) :=
  core_tail_tendsto_filter (x:=fun x : ℝ => x) (β:=β) K tendsto_id hβ

end Paper.Occupied
