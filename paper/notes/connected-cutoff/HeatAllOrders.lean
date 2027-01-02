import HeatScaling

/-! # Step 05. A single heat and locality schedule for every polynomial order

Both parameters depend on the lattice size alone. The local trace remains
in the action. The estimate concerns the total log weight on all regular
link configurations, uniformly in the cut.
-/

namespace Paper.Reflection
open Filter Matrix YM.CF
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] YM.CF.opCStarAlgebra

private lemma squared_log_decay {x : ℝ} (hx : 1 ≤ x) (q : ℕ)
    (hq : (q:ℝ) ≤ Real.log x) :
    Real.exp (-(8 * Real.log x ^ 2) * Real.sqrt (1/2)) ≤ (x^q)⁻¹ ∧
    rho ^ ⌈3072 * Real.log x ^ 2⌉₊ ≤ (x^q)⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  have hl : (q:ℝ) * Real.log x ≤ Real.log x ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hq (Real.log_nonneg hx)
  have he : Real.exp (-((q:ℝ) * Real.log x)) = (x^q)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]
  rw [← he]
  constructor
  · have hg : (1:ℝ)/2 ≤ Real.sqrt (1/2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (Real.log x)),
      hl, sq_nonneg (Real.log x)]
  · have hh : rho ≤ Real.exp (-(1/512:ℝ)) :=
      le_trans (by norm_num [rho]) (Real.add_one_le_exp (-(1/512:ℝ)))
    refine (pow_le_pow_left₀ rho_pos.le hh _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [Nat.le_ceil (3072 * Real.log x ^ 2), hl, sq_nonneg (Real.log x)]

/-- Above the explicit size threshold, the whole-volume error is at most
196614 / N^(p+1). Only the threshold depends on the requested order. -/
theorem all_orders_heat_bound {N : ℕ+} (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (p : ℕ)
    (hp : ((p+7 : ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    let A := hermitianWilson cut (fermionLinks U)
    let u := 8 * Real.log (N.val:ℝ) ^ 2
    let k := ⌈3072 * Real.log (N.val:ℝ) ^ 2⌉₊
    |(Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (localTraceMatrix A k)).re - 6 * (N.val:ℝ)^4 * Real.log 2)| ≤
        196614 / (N.val:ℝ)^(p+1) := by
  intro A u k
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hn := zero_lt_one.trans_le hx
  have hu : 0 ≤ u := by unfold u; positivity
  have hux : u ≤ 8 * (N.val:ℝ)^2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (Real.log_nonneg hx)
      (by linarith only [Real.log_le_sub_one_of_pos hn]) _
  obtain ⟨he, hk⟩ := squared_log_decay hx (p+7) hp
  refine (local_log_weight_error cut U h hu k).trans ?_
  calc
    _ ≤ 6 * (N.val:ℝ)^4 * ((N.val:ℝ)^2 * ((N.val:ℝ)^(p+7))⁻¹ +
        4096 * (8 * (N.val:ℝ)^2) * ((N.val:ℝ)^(p+7))⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx)))
        (mul_le_mul (mul_le_mul_of_nonneg_left hux (by norm_num))
          hk (pow_nonneg rho_pos.le _) (by positivity))
    _ = _ := by rw [pow_add, pow_succ]; field_simp; ring

/-- For every growing lattice sequence the same choice of u and k works
simultaneously for all fixed powers, and its range in period units vanishes. -/
theorem all_orders_heat_limit (N : ℕ → ℕ+) (hN : Tendsto (fun n => (N n).val) atTop atTop)
    (cut : ∀ n, Lattice (N n)) (U : ∀ n, GaugeField (N n*2))
    (h : ∀ n, Regular (fermionLinks (U n))) :
    (∀ p : ℕ, Tendsto (fun n =>
      let A := hermitianWilson (cut n) (fermionLinks (U n))
      let u := 8 * Real.log ((N n).val:ℝ) ^ 2
      let k := ⌈3072 * Real.log ((N n).val:ℝ) ^ 2⌉₊
      ((N n).val:ℝ)^p *
        ((Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
          (u / 4 * (Matrix.trace (localTraceMatrix A k)).re -
            6 * ((N n).val:ℝ)^4 * Real.log 2))) atTop (𝓝 0)) ∧
    Tendsto (fun n => ((2 + ⌈3072 * Real.log ((N n).val:ℝ) ^ 2⌉₊ * 2 : ℕ) : ℝ) /
      ((N n).val:ℝ)) atTop (𝓝 0) := by
  let x := fun n => ((N n).val:ℝ)
  have ht : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  constructor
  · intro p
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (196614:ℝ))).div_atTop ht)
      (Eventually.of_forall fun n => norm_nonneg _) ?_
    filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop ((p+7 : ℕ):ℝ))] with n hn
    have hx : 0 < ((N n).val:ℝ) := by exact_mod_cast (N n).pos
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N n).val:ℝ)^p)]
    refine (mul_le_mul_of_nonneg_left (all_orders_heat_bound (cut n) (U n) (h n) p hn)
      (by positivity : 0 ≤ ((N n).val:ℝ)^p)).trans ?_
    unfold x
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  · have hlog : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hb : Tendsto (fun n => 4 / x n + 6144 * (Real.log (x n) ^ 2 / x n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := (4:ℝ))).div_atTop ht).add ((hlog.comp ht).const_mul 6144)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => by positivity) ?_
    intro n
    have hp : 0 < x n := by unfold x; exact_mod_cast (N n).pos
    have hk := Nat.ceil_lt_add_one (show 0 ≤ 3072 * Real.log (x n) ^ 2 by positivity)
    dsimp only
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    dsimp [x] at *
    linarith only [hk]

end Paper.Reflection
