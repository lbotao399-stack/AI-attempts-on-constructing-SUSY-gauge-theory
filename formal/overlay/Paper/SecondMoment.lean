import Paper.Liftable

/-! # The projected reweighting has divergent normalized second moment -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open Occupied

/-- Scalar insertions in the positive gauge law use the same orientation
and normalization as the target. -/
theorem scalar_expectation {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    (R : GaugeField (N*2) → ℝ) :
    expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N)) =
      (↑((∫ U, R U * vacuumDensity β c U ∂gaugeMeasure (N*2)) /
        (∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2))) : ℂ) := by
  have e (A : GaugeField (N*2) → ℝ) :
      latticeIntegral β c (fun U => (A U : ℂ) • (1 : Grassmann N)) =
      (↑(∫ U, A U * vacuumDensity β c U ∂gaugeMeasure (N*2)) : ℂ) * massIntegral N := by
    rw [latticeIntegral,← integral_complex_ofReal,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [mul_smul_comm,mul_one,map_smul,smul_eq_mul,mul_left_comm,Complex.ofReal_mul,
      mul_assoc,vacuum_real β hc]
    exact congrArg ((A U : ℂ) * ·) (masked_vacuum _ (wilsonFamily N β hc).regular U)
  have q := e (fun _ => 1)
  simp only [Complex.ofReal_one,one_smul,one_mul] at q
  rw [expectation,e,q,mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]

/-- Cauchy-Schwarz with the probability of the support replaced by any
positive upper bound. The scalar R can vanish on part of that support. -/
theorem square_cost {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ρ R : X → ℝ} {S : Set X} (m : MeasurableSet S)
    (i : Integrable ρ μ) (n : ∀ x, 0 ≤ ρ x) (z : 0 < ∫ x, ρ x ∂μ)
    (a : Measurable R) {C : ℝ} (b : ∀ x, ‖R x‖ ≤ C)
    (s : ∀ x, x ∉ S → R x = 0) {q : ℝ} (p : 0 < q)
    (k : (∫ x in S, ρ x ∂μ) / (∫ x, ρ x ∂μ) ≤ q) :
    ((∫ x, R x * ρ x ∂μ) / (∫ x, ρ x ∂μ))^2 ≤
      q * ((∫ x, R x^2 * ρ x ∂μ) / (∫ x, ρ x ∂μ)) := by
  let D := ∫ x, R x * ρ x ∂μ
  let L := q * ∫ x, ρ x ∂μ
  have h : 0 < L := mul_pos p z
  have j := i.bdd_mul a.aestronglyMeasurable (ae_of_all _ b)
  have y := i.bdd_mul (a.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (b x) 2)
  have t : ∀ x, (2*L*D) * (R x * ρ x) ≤
      L^2 * (R x^2 * ρ x) + D^2 * S.indicator ρ x := by
    intro x
    by_cases e : x ∈ S
    · rw [Set.indicator_of_mem e]
      linarith only [mul_nonneg (sq_nonneg (L*R x-D)) (n x)]
    simp [s x e,e]
  have f := integral_mono (j.const_mul (2*L*D))
    ((y.const_mul (L^2)).add ((i.indicator m).const_mul (D^2))) t
  simp only [Pi.add_apply] at f
  rw [integral_const_mul,integral_add (y.const_mul (L^2)) ((i.indicator m).const_mul (D^2)),
    integral_const_mul,integral_const_mul,integral_indicator m] at f
  have w : D^2 ≤ L * ∫ x, R x^2 * ρ x ∂μ := by
    apply le_of_mul_le_mul_left _ h
    have e : (∫ x in S, ρ x ∂μ) ≤ L := (div_le_iff₀ z).mp k
    change 2*L*D*D ≤ _ at f
    linarith only [f,mul_le_mul_of_nonneg_left e (sq_nonneg D)]
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) z]
  change D^2 * _ ≤ _
  unfold L at w
  linarith only [mul_le_mul_of_nonneg_right w z.le]

/-- The normalized second moment cannot be small if the smooth
probability of admitting a sharp lift is small. -/
theorem projected_square {c : SU2 → ℝ} (hc : IsCutoff c)
    (β : ℝ) {t : ℝ} (u : 0 < t) (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U)
    {q : ℝ} (p : 0 < q)
    (k : ‖expectation β c ((liftable N t).indicator (fun _ => (1 : Grassmann N)))‖ ≤ q) :
    let R := fun U => projected β c t F (read U)
    q⁻¹ ≤ (expectation β c (fun U => ((R U ^ 2 : ℝ) : ℂ) • (1 : Grassmann N))).re /
      (expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N))).re^2 := by
  intro R
  obtain ⟨a,C,b⟩ := projected_bounded hc β u F f s
  obtain ⟨i,z⟩ := vacuum_mass N β hc
  have m := (liftable_closed N t).measurableSet
  rw [vacuum_event β hc m,Complex.norm_of_nonneg (div_nonneg
    (setIntegral_nonneg m (fun U _ => vacuum_nonneg β hc U)) z.le)] at k
  have y : ∀ U, ‖R U‖ ≤ C := by
    intro U
    rw [Real.norm_of_nonneg (b (read U)).1]
    exact (b _).2
  have e := square_cost m i (vacuum_nonneg β hc) z
    (a.comp read_continuous.measurable) y (projected_support β c t F) p k
  have l := (Complex.lt_def.mp (projected_vacuum hc β u F f s)).1
  change 0 < (expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N))).re at l
  rw [le_div_iff₀ (pow_pos l 2),inv_mul_le_iff₀ p,scalar_expectation hc β R,
    scalar_expectation hc β (fun U => R U^2),Complex.ofReal_re,Complex.ofReal_re]
  exact e

/-- The lower bound forces divergence for every sequence of continuous
sharp actions. The periods can grow faster than the displayed mesh. -/
theorem second_moment_diverges {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β t : ℕ → ℝ) (b C : ℝ) (hb : 1 < b)
    (mesh : ∀ j, b^j ≤ ((n j).val:ℝ)) (grow : Tendsto β atTop atTop)
    (bound : ∀ᶠ j in atTop, β j ≤ C * (j:ℝ))
    (shrink : Tendsto t atTop (𝓝 0)) (pos : ∀ᶠ j in atTop, 0 < t j)
    (F : ∀ j, GaugeField (n j*2) → ℝ) (f : ∀ j, Continuous (F j)) :
    Tendsto (fun j : ℕ =>
      let R := fun U => projected (β j) c (t j) (F j) (read U)
      (expectation (β j) c (fun U => ((R U ^ 2 : ℝ) : ℂ) • (1 : Grassmann (n j)))).re /
      (expectation (β j) c (fun U => (R U : ℂ) • (1 : Grassmann (n j)))).re^2)
        atTop atTop := by
  have e := tendsto_zero_iff_norm_tendsto_zero.mp
    (smooth_lift_limit hc n β t b C hb mesh grow bound shrink pos)
  obtain ⟨r,u,h⟩ := uniform_support hc
  refine tendsto_atTop.2 fun K => ?_
  have p : 0 < (max K 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  filter_upwards [pos,shrink.eventually (gt_mem_nhds u),e.eventually (gt_mem_nhds p)] with j a v k
  refine le_trans (le_max_left K 1) ?_
  have z := projected_square hc (β j) a _ (f j) (h _ _ _ v.le) p (le_of_lt k)
  rwa [inv_inv] at z

end
end Paper.Readings
