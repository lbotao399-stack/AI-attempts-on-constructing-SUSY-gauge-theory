import GoT.Compat
import GoT.Stmt.VacuumMean

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

namespace VacuumMean

/-- Translation is continuous in `L¹` on test functions. -/
theorem translate_L1 (f : Test) : Tendsto (fun z : E4 => ∫ x, ‖f (x - z) - f x‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, (1 + ‖x‖) ^ 5 * ‖f x‖ ≤ C := ⟨_, fun x => by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) le_rfl le_rfl f x⟩
  have ig : MeasureTheory.Integrable (fun x : E4 => 32 * C * (1 + ‖x‖) ^ (-(5 : ℝ)) + ‖f x‖) :=
    ((integrable_one_add_norm (by simp; norm_num)).const_mul _).add
      (f.integrable (μ := MeasureTheory.volume)).norm
  have h0 : (0 : ℝ) = ∫ x : E4, ‖f (x - 0) - f x‖ := by simp
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ x : E4, ‖f (x - 0) - f x‖) from congrArg _ h0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ig ?_
  · refine Eventually.of_forall fun z => Continuous.aestronglyMeasurable ?_
    have := f.continuous
    fun_prop
  · filter_upwards [Metric.closedBall_mem_nhds (0 : E4) one_pos] with z hz
    refine Eventually.of_forall fun x => ?_
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    have p : 0 < 1 + ‖x‖ := by positivity
    have a : 1 + ‖x‖ ≤ 2 * (1 + ‖x - z‖) := by
      have : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
      linarith [norm_nonneg (x - z)]
    have b : (1 + ‖x‖) ^ 5 ≤ 32 * (1 + ‖x - z‖) ^ 5 := by
      calc (1 + ‖x‖) ^ 5 ≤ (2 * (1 + ‖x - z‖)) ^ 5 := pow_le_pow_left₀ p.le a 5
        _ = _ := by ring
    have e : (1 + ‖x‖) ^ (-(5 : ℝ)) = ((1 + ‖x‖) ^ 5)⁻¹ := by
      rw [Real.rpow_neg p.le]; norm_cast
    rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [hC (x - z), mul_le_mul_of_nonneg_right b (norm_nonneg (f (x - z)))]
  · refine Eventually.of_forall fun x => Continuous.tendsto ?_ 0
    have := f.continuous
    fun_prop

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

theorem avg_integrable (f : Test) (R : ℝ) (v : H) :
    MeasureTheory.Integrable (fun x => f x • U.trans (R • x) v) :=
  (f.integrable (μ := MeasureTheory.volume)).smul_bdd ‖v‖
    ((U.trans_continuous v).comp (continuous_const_smul R)).aestronglyMeasurable
    (Eventually.of_forall fun x => by simp)

theorem avg_norm (f : Test) (R : ℝ) (v : H) :
    ‖∫ x, f x • U.trans (R • x) v‖ ≤ (∫ x, ‖f x‖) * ‖v‖ := by
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, LinearIsometryEquiv.norm_map]
  exact MeasureTheory.integral_mul_const _ _

theorem avg_sub (f : Test) (R : ℝ) (v w : H) : ∫ x, f x • U.trans (R • x) (v - w) =
    (∫ x, f x • U.trans (R • x) v) - ∫ x, f x • U.trans (R • x) w := by
  simp only [map_sub, smul_sub]
  exact MeasureTheory.integral_sub (avg_integrable U f R v) (avg_integrable U f R w)

theorem avg_add (f : Test) (R : ℝ) (v w : H) : ∫ x, f x • U.trans (R • x) (v + w) =
    (∫ x, f x • U.trans (R • x) v) + ∫ x, f x • U.trans (R • x) w := by
  simp only [map_add, smul_add]
  exact MeasureTheory.integral_add (avg_integrable U f R v) (avg_integrable U f R w)

theorem avg_smul (f : Test) (R : ℝ) (c : ℂ) (v : H) : ∫ x, f x • U.trans (R • x) (c • v) =
    c • ∫ x, f x • U.trans (R • x) v := by
  simp only [map_smul, smul_comm _ c]
  exact MeasureTheory.integral_smul _ _

/-- Averages of `U(y) w - w` tend to zero. -/
theorem avg_coboundary (f : Test) (y : E4) (w : H) :
    Tendsto (fun R : ℝ => ∫ x, f x • U.trans (R • x) (U.trans y w - w)) atTop (𝓝 0) := by
  have l : Tendsto (fun R : ℝ => R⁻¹ • y) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y
  have m := ((translate_L1 f).comp l).mul_const ‖w‖
  rw [zero_mul] at m
  refine squeeze_zero_norm' ?_ m
  filter_upwards [eventually_gt_atTop 0] with R R0
  have s : ∫ x, f x • U.trans (R • x) (U.trans y w) =
      ∫ x, f (x - R⁻¹ • y) • U.trans (R • x) w := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x => f (x - R⁻¹ • y) • U.trans (R • x) w) (R⁻¹ • y)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right, smul_add, smul_inv_smul₀ R0.ne', U.trans_add]
  have i : MeasureTheory.Integrable (fun x => f (x - R⁻¹ • y) • U.trans (R • x) w) :=
    ((f.integrable (μ := MeasureTheory.volume)).comp_sub_right (R⁻¹ • y)).smul_bdd ‖w‖
      ((U.trans_continuous w).comp (continuous_const_smul R)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  rw [avg_sub, s, ← MeasureTheory.integral_sub i (avg_integrable U f R w)]
  simp only [← sub_smul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, LinearIsometryEquiv.norm_map, Function.comp]
  exact MeasureTheory.integral_mul_const _ _

/-- The mean ergodic theorem: if the invariant vectors are the multiples of the unit vector `Ω`,
averages of translates converge to the component along `Ω`. -/
theorem mean [CompleteSpace H] {Ω : H} (n : ‖Ω‖ = 1) (inv : ∀ x, U.trans x Ω = Ω)
    (uniq : ∀ v, (∀ x, U.trans x v = v) → v ∈ Submodule.span ℂ {Ω}) (f : Test)
    (one : ∫ x, f x = 1) (v : H) :
    Tendsto (fun R : ℝ => ∫ x, f x • U.trans (R • x) v) atTop (𝓝 (⟪Ω, v⟫_ℂ • Ω)) := by
  have oo : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n]; simp
  let G : Submodule ℂ H :=
    { carrier := {v | Tendsto (fun R : ℝ => ∫ x, f x • U.trans (R • x) v) atTop
        (𝓝 (⟪Ω, v⟫_ℂ • Ω))}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        have := Tendsto.add ha hb
        simpa only [Set.mem_setOf_eq, avg_add, inner_add_right, add_smul] using this
      smul_mem' := fun c a ha => by
        have := Tendsto.const_smul ha c
        simpa only [Set.mem_setOf_eq, avg_smul, inner_smul_right, MulAction.mul_smul] using this }
  have cob (y : E4) (w : H) : U.trans y w - w ∈ G := by
    change Tendsto _ _ _
    have e : ⟪Ω, U.trans y w⟫_ℂ = ⟪Ω, w⟫_ℂ := by
      conv_lhs => rw [← inv y]
      exact (U.trans y).inner_map_map _ _
    rw [inner_sub_right, e, sub_self, zero_smul]
    exact avg_coboundary U f y w
  have vac : Ω ∈ G := by
    change Tendsto _ _ _
    simp only [inv, oo, one_smul]
    rw [_root_.integral_smul_const, one, one_smul]
    exact tendsto_const_nhds
  have perp : Gᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => ?_
    rw [Submodule.mem_orthogonal'] at hu
    have fix (y : E4) : U.trans y u = u := by
      have h := hu _ (cob y u)
      rw [inner_sub_right, sub_eq_zero] at h
      have k : ⟪U.trans y u, u⟫_ℂ = ⟪u, u⟫_ℂ := by
        rw [← inner_conj_symm, h, inner_conj_symm]
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, (U.trans y).inner_map_map, h, k]
      ring
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (uniq u fix)
    have := hu Ω vac
    rw [inner_smul_left, oo, mul_one, map_eq_zero] at this
    rw [this, zero_smul]
  have dense : v ∈ closure (G : Set H) := by
    have := (Submodule.topologicalClosure_eq_top_iff (K := G)).mpr perp
    rw [← Submodule.topologicalClosure_coe, this]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε ε0
  set M := ∫ x, ‖f x‖
  have M0 : 0 ≤ M := MeasureTheory.integral_nonneg fun x => norm_nonneg _
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp dense (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto _ _ _ from hg) (ε / 2) (by positivity)
  refine ⟨N, fun R hR => ?_⟩
  have a := hN R hR
  rw [dist_eq_norm] at a d ⊢
  have b := avg_norm U f R (v - g)
  have c : ‖⟪Ω, v - g⟫_ℂ • Ω‖ ≤ ‖v - g‖ := by
    rw [norm_smul, n, mul_one]
    exact (norm_inner_le_norm (𝕜 := ℂ) Ω (v - g)).trans_eq (by rw [n, one_mul])
  have e : (∫ x, f x • U.trans (R • x) v) - ⟪Ω, v⟫_ℂ • Ω =
      ((∫ x, f x • U.trans (R • x) (v - g)) - ⟪Ω, v - g⟫_ℂ • Ω) +
        ((∫ x, f x • U.trans (R • x) g) - ⟪Ω, g⟫_ℂ • Ω) := by
    rw [avg_sub, inner_sub_right, sub_smul]; abel
  have t : (M + 1) * ‖v - g‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at d
    linarith
  rw [e]
  calc _ ≤ (M * ‖v - g‖ + ‖v - g‖) + ‖(∫ x, f x • U.trans (R • x) g) - ⟪Ω, g⟫_ℂ • Ω‖ :=
        (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add b c)) _)
    _ < ε := by linarith

end VacuumMean

theorem Proof.VacuumMean : Stmt.VacuumMean := fun T h f one v =>
  VacuumMean.mean T.U h.vacuum_norm h.vacuum_trans h.vacuum_unique f one v

end GoT
