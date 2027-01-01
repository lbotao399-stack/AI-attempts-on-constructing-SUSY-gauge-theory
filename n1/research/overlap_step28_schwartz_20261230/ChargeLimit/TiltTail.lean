import ChargeLimit.TiltExcursion

/-! An exponential bound for actual tail probabilities and arbitrary signed observables vanishing on a smaller cube. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

theorem Lower.excursion (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r) (hk : 0 < κ)
    (hd : Potential r V) (hc : Centered r V) (ha : 0 < a)
    (hi : IntegrableOn (fun x => density V x * f x) (domain I r))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ closedBall 0 r, |f x| ≤ C)
    (hz : ∀ x ∈ closedBall 0 r, ‖x‖ < a → f x = 0) :
    |mean r V f| ≤ C * (2 * Fintype.card I * Real.exp (-κ*a^2/2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.envelope_bound hr hk hd hc a) hC)
  rw [← mean_scale,mean,mean,abs_div,abs_of_pos (hd.positive hr)]
  apply div_le_div_of_nonneg_right _ (hd.positive hr).le
  have hu : Regular r (fun x : Space I => C * envelope κ a x) :=
    fun x hx => continuousAt_const.mul (envelope_regular _ _ _ x hx)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on hi.norm (hu.weighted hd hr) (measurable_domain I r)
  intro x hx
  have hh := radius hr hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < density V x from Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases lt_or_ge ‖x‖ a with hl|hl
  · rw [hz x hh hl,abs_zero]
    exact mul_nonneg hC (envelope_pos _ _ _)
  exact (hb _ hh).trans (le_mul_of_one_le_right hC (envelope_ge hk ha hl))

theorem Lower.tail (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r) (hk : 0 < κ)
    (hd : Potential r V) (hc : Centered r V) (ha : 0 < a) :
    mean r V ({x : Space I | a ≤ ‖x‖}.indicator fun _ => 1) ≤
      2 * Fintype.card I * Real.exp (-κ*a^2/2) := by
  let A := {x : Space I | a ≤ ‖x‖}
  have hm : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hi : IntegrableOn (fun x => density V x * A.indicator (fun _ => 1) x) (domain I r) := by
    simp only [← Set.indicator_mul_right,mul_one]
    exact ((fixed hd.cont).integrable hr).indicator hm
  apply (le_abs_self _).trans
  apply le_trans _ (one_mul _).le
  refine hs.excursion hr hk hd hc ha hi zero_le_one ?_ ?_
  · intro x _
    by_cases h : x ∈ A <;> simp [h]
  exact fun x _ hx => indicator_of_notMem (show x ∉ A from not_le.mpr hx) _

end ChargeLimit.Brascamp.Mesh
