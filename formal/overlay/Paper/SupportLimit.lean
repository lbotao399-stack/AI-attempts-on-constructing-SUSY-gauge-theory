import Paper.SupportCost
import Paper.Reweight
import YM.Pressure.Seeds

/-! # A separating test for the smooth and sharp gauge laws

Use the actual radius function of the initial flow. The indicator of
all small faces changes with the cutoff. No conclusion is drawn about
limits of the fixed physical words from this test. -/

namespace Paper.Occupied
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

theorem inverse_power {q : ℝ} (n : ℕ) (h : 0 ≤ q) :
    ((1+q)^n)⁻¹ ≤ Real.exp (-((n:ℝ) * q / (1+q))) := by
  have d : 0 < 1+q := by positivity
  have z : (1+q)⁻¹ ≤ Real.exp (-(q/(1+q))) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  rw [show -((n:ℝ) * q / (1+q)) = n * (-(q/(1+q))) by ring, Real.exp_nat_mul,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) z n

theorem separation_bound (N : ℕ+) {β t : ℝ}
    (h : 24*β*t^2 ≤ Real.log (N.val:ℝ)) :
    ((1 + Real.exp (-(48*β*t^2))/64)^(N.val^4))⁻¹ ≤
      Real.exp (-((N.val:ℝ)^2 / 65)) := by
  have y : 1 ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have p : 0 < (N.val:ℝ) := by linarith
  have a : 1 ≤ (N.val:ℝ)^2 := one_le_pow₀ y
  have b : 1 ≤ (N.val:ℝ)^2 * Real.exp (-(48*β*t^2)) := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow]
    push_cast
    linarith
  refine (inverse_power _ (by positivity)).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  push_cast
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg (N.val:ℝ))
  have d := mul_le_mul_of_nonneg_right a
    (mul_nonneg (sq_nonneg (N.val:ℝ)) (Real.exp_pos (-(48*β*t^2))).le)
  linarith only [c,d]

/-- A uniform estimate for all periods and cutoffs satisfying the displayed
inequality, followed by the limit along any such sequence. -/
theorem support_limit {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β t : ℕ → ℝ)
    (grow : Tendsto (fun j => (↑(n j).val : ℝ)) atTop atTop)
    (shrink : Tendsto t atTop (𝓝 0))
    (p : ∀ᶠ j in atTop, 0 ≤ β j ∧ 0 < t j ∧ 24*β j*t j^2 ≤ Real.log ((n j).val:ℝ)) :
    Tendsto (fun j => expectation (β j) c ((hardSet (n j*2) (t j)).indicator
       (fun _ => (1 : Grassmann (n j))))) atTop (𝓝 0) := by
  obtain ⟨r,u,b⟩ := smooth_hard_probability hc
  have v : Tendsto (fun j => ((n j).val : ℝ)^2 / 65) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp grow).atTop_div_const (by norm_num)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp v)
  filter_upwards [p,shrink.eventually (gt_mem_nhds u)] with j hj h
  exact (b _ _ hj.1 hj.2.1 h.le _).trans (separation_bound _ hj.2.2)

/-- Directly from the definition of the November threshold. -/
theorem threshold_zero : Tendsto YM.Pressure.temp atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4)
  have k : Tendsto (fun x => Real.log x / 4) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp k)
  · exact Eventually.of_forall fun x => by unfold YM.Pressure.temp; positivity
  filter_upwards [Real.tendsto_log_atTop.eventually h,eventually_gt_atTop (1:ℝ)] with x hx hy
  have p : 0 < x := by linarith
  have s : (Real.log (Real.log x))^2 ≤ 1/4 * Real.log x := by
    simpa only [Real.rpow_one,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (Real.log x))),
      abs_of_pos (Real.log_pos hy)] using hx
  change YM.Pressure.temp x ≤ Real.exp (-(Real.log x/4))
  rw [YM.Pressure.temp,← Real.exp_log (Real.sqrt_pos.mpr p),← Real.exp_neg,← Real.exp_add,
    Real.log_sqrt p.le,Real.exp_le_exp]
  linarith

/-- On the geometric mesh the inverse coupling need only have an affine
upper bound. An additive calibration constant is allowed. -/
theorem on_mesh {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β : ℕ → ℝ) (x d b C : ℝ) (hd : 0 < d) (hb : 1 < b)
    (mesh : ∀ j, b^j ≤ ((n j).val:ℝ))
    (coupling : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ C * (j:ℝ)) :
    Tendsto (fun j => expectation (β j) c
      ((hardSet (n j*2) (YM.Pressure.temp (x + j*d))).indicator
        (fun _ => (1 : Grassmann (n j))))) atTop (𝓝 0) := by
  have y : Tendsto (fun j : ℕ => x + j*d) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((k-x)/d))] with j hj
    have u : (k-x)/d ≤ (j:ℝ) := hj
    linarith only [(div_le_iff₀ hd).mp u]
  have t := threshold_zero.comp y
  have v : Tendsto (fun j : ℕ => 24*C * YM.Pressure.temp (x+j*d)^2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (t.pow 2).const_mul (24*C)
  refine support_limit hc n β _ (tendsto_atTop_mono mesh
    (tendsto_pow_atTop_atTop_of_one_lt hb)) t ?_
  filter_upwards [coupling,y.eventually_gt_atTop 0,
    v.eventually (gt_mem_nhds (Real.log_pos hb))] with j hj hx he
  have k : 0 < x + j*d := hx
  refine ⟨hj.1,by unfold YM.Pressure.temp; positivity,?_⟩
  refine le_trans ?_ (Real.log_le_log (pow_pos (by linarith : 0 < b) _) (mesh j))
  rw [Real.log_pow]
  have l : 24*C * YM.Pressure.temp (x+j*d)^2 < Real.log b := he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg j))
  linarith only [mul_le_mul_of_nonneg_right hj.2 (sq_nonneg (YM.Pressure.temp (x+j*d)))]

theorem reweighted_event {c : SU2 → ℝ} (hc : IsCutoff c)
    (β : ℝ) {t : ℝ} (u : 0 < t) (F : GaugeField (N*2) → ℝ) (p : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    expectation β c (fun U => (relative β c t F U : ℂ) •
      (hardSet (N*2) t).indicator (fun _ => (1 : Grassmann N)) U) /
      expectation β c (fun U => (relative β c t F U : ℂ) • (1 : Grassmann N)) = 1 := by
  have e : (fun U => (relative β c t F U : ℂ) •
      (hardSet (N*2) t).indicator (fun _ => (1 : Grassmann N)) U) =
      fun U => (relative β c t F U : ℂ) • (1 : Grassmann N) := by
    funext U
    by_cases h : U ∈ hardSet (N*2) t
    · simp [h]
    simp [h,relative]
  rw [e,div_self (relative_positive hc β u F p s).ne']

/-- The test is bounded by one and depends on the entire lattice.
It is not a fixed product of the local fields in the target proposition. -/
theorem separating_test {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β t : ℕ → ℝ)
    (grow : Tendsto (fun j => (↑(n j).val : ℝ)) atTop atTop)
    (shrink : Tendsto t atTop (𝓝 0))
    (p : ∀ᶠ j in atTop, 0 ≤ β j ∧ 0 < t j ∧ 24*β j*t j^2 ≤ Real.log ((n j).val:ℝ))
    (F : ∀ j, GaugeField (n j*2) → ℝ) (f : ∀ j, Continuous (F j)) :
    Tendsto (fun j =>
      let A := (hardSet (n j*2) (t j)).indicator (fun _ => (1 : Grassmann (n j)))
      let R := relative (β j) c (t j) (F j)
      expectation (β j) c (fun U => (R U : ℂ) • A U) /
        expectation (β j) c (fun U => (R U : ℂ) • (1 : Grassmann (n j))) -
        expectation (β j) c A) atTop (𝓝 1) := by
  obtain ⟨r,u,b⟩ := uniform_support hc
  have a := (tendsto_const_nhds (x:=(1:ℂ))).sub (support_limit hc n β t grow shrink p)
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [p,shrink.eventually (gt_mem_nhds u)] with j hj ht
  dsimp only
  rw [reweighted_event hc _ hj.2.1 _ (f j) (b _ _ _ ht.le)]

end
end Paper.Occupied
