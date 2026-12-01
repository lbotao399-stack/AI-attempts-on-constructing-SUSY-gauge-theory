import YM.Next.STATIONARY.OneLoop.MomentumIntegral

/-!
# Radial bounds on the four-dimensional momentum cube

The norm, half-open integration cube and Fourier normalization are the
October submission's `Gaia`, `boundsEarth` and `cartWeight` from
`OneLoop/MomentumIntegral.lean` at b379615f559643d30b49fb2e05e1efb83d755fc8.
-/

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix Finset
  Metric MeasureTheory
open scoped Topology BigOperators ENNReal

private theorem radial_ball {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ x : Gaia in closedBall 0 R, f ‖x‖) =
      2*Real.pi^2 * ∫ r : ℝ in 0..R, r^3*f r := by
  rw [← integral_indicator measurableSet_closedBall]
  have point (x : Gaia) : (closedBall (0:Gaia) R).indicator (fun x => f ‖x‖) x
      = (Set.Iic R).indicator f ‖x‖ := by
    by_cases hx : ‖x‖ ≤ R <;> simp [Set.indicator, hx]
  simp_rw [point]
  rw [MeasureTheory.integral_fun_norm_addHaar volume, intervalIntegral.integral_of_le hR,
    show Module.finrank ℝ Gaia=4 from finrank_euclideanSpace_fin]
  have vol : volume.real (ball (0:Gaia) 1)=Real.pi^2/2 := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, solidGaia zero_le_one]; ring
  rw [vol]
  have point' (r : ℝ) : r^(4-1) • (Set.Iic R).indicator f r =
      (Set.Iic R).indicator (fun x : ℝ => x^3*f x) r := by
    by_cases h : r ≤ R <;> simp [Set.indicator, h]
  simp_rw [point']
  rw [setIntegral_indicator measurableSet_Iic]
  have inter : Set.Ioi (0:ℝ) ∩ Set.Iic R = Set.Ioc 0 R := by ext; simp
  rw [inter]
  simp; ring

/-- The centered source cube is contained in the ball of radius two pi. -/
private theorem earth_radial_le (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ r, 0 ≤ f r) :
    cartWeight*(∫ x : Gaia in boundsEarth, f ‖x‖) ≤
      cartWeight*(2*Real.pi^2*(∫ r : ℝ in 0..2*Real.pi, r^3*f r)) := by
  rw [← radial_ball (by positivity : (0:ℝ) ≤ 2*Real.pi) f]
  apply mul_le_mul_of_nonneg_left _ cart_weight_pos.le
  exact setIntegral_mono_set ((hf.comp continuous_norm).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)) (Eventually.of_forall fun x => hn _)
    (Eventually.of_forall fun x => earth_bounded x)

private theorem square_bound {μ d R : ℝ} (hm : 0 < μ) (hd : 0 < d) (hR : 0 ≤ R) :
    (∫ r : ℝ in 0..R, r^3*(μ^2+d*r^2)⁻¹) ≤ R^2/(2*d) := by
  have pos (r : ℝ) : 0 < μ^2+d*r^2 := by positivity
  have ct : Continuous (fun r : ℝ => r^3*(μ^2+d*r^2)⁻¹) := by fun_prop (disch := exact fun x => (pos x).ne')
  calc
    _ ≤ ∫ r : ℝ in 0..R, r/d := by
      refine intervalIntegral.integral_mono_on hR (ct.intervalIntegrable 0 R)
        ((continuous_id.div_const d).intervalIntegrable 0 R) ?_
      intro r hr
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pos r) hd]
      nlinarith only [mul_nonneg (sq_nonneg μ) hr.1]
    _ = _ := by rw [intervalIntegral.integral_div, integral_id]; ring

private theorem sixth_bound {μ d R : ℝ} (hm : 0 < μ) (hd : 0 < d) :
    (∫ r : ℝ in 0..R, r^3*((μ^2+d*r^2)^3)⁻¹) ≤ 1/(4*μ^2*d^2) := by
  have pos (r : ℝ) : 0 < μ^2+d*r^2 := by positivity
  let F (r : ℝ) := r^4/(4*μ^2*(μ^2+d*r^2)^2)
  have der (r : ℝ) : HasDerivAt F (r^3*((μ^2+d*r^2)^3)⁻¹) r := by
    unfold F
    convert (hasDerivAt_pow 4 r).div
      (((((hasDerivAt_pow 2 r).const_mul d).const_add (μ^2)).pow 2).const_mul (4*μ^2))
      (by positivity : 4*μ^2*(μ^2+d*r^2)^2 ≠ 0) using 1
    all_goals first | rfl | (simp only [Pi.pow_apply]; field_simp [(pos r).ne', hm.ne']; ring)
  have ct : Continuous (fun r : ℝ => r^3*((μ^2+d*r^2)^3)⁻¹) := by
    fun_prop (disch := exact fun x => pow_ne_zero _ (pos x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (ct.intervalIntegrable 0 R)]
  simp only [F, zero_pow (by decide : 4 ≠ 0), _root_.zero_div, sub_zero]
  rw [div_le_div_iff₀ (by positivity : 0 < 4*μ^2*(μ^2+d*R^2)^2)
    (by positivity : 0 < 4*μ^2*d^2)]
  have hsq := pow_le_pow_left₀ (mul_nonneg hd.le (sq_nonneg R))
    (le_add_of_nonneg_left (sq_nonneg μ) : d*R^2 ≤ μ^2 + d*R^2) 2
  nlinarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4*μ^2)]

theorem radial_weight_bounds {μ : ℝ} (hm : 0 < μ) :
    cartWeight*(∫ x : Gaia in boundsEarth, (μ^2+(4/Real.pi^2)*‖x‖^2)⁻¹)
      ≤ Real.pi^2/16 ∧
    cartWeight*(∫ x : Gaia in boundsEarth, ((μ^2+(4/Real.pi^2)*‖x‖^2)^3)⁻¹)
      ≤ Real.pi^2/(512*μ^2) := by
  let d := 4/Real.pi^2
  have hd : 0 < d := by unfold d; positivity
  have pos (r : ℝ) : 0 < μ^2+d*r^2 := by positivity
  constructor
  · refine (earth_radial_le (fun r => (μ^2+d*r^2)⁻¹)
      (by fun_prop (disch := exact fun x => (pos x).ne')) (fun r => (inv_pos.mpr (pos r)).le)).trans ?_
    have h := square_bound hm hd (by positivity : (0:ℝ) ≤ 2*Real.pi)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi^2))
      cart_weight_pos.le).trans_eq
    unfold d cartWeight; field_simp; ring
  · refine (earth_radial_le (fun r => ((μ^2+d*r^2)^3)⁻¹)
      (by fun_prop (disch := exact fun x => pow_ne_zero _ (pos x).ne')) (fun r => by positivity)).trans ?_
    have h := sixth_bound (R:=2*Real.pi) hm hd
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi^2))
      cart_weight_pos.le).trans_eq
    unfold d cartWeight; field_simp; ring

/-- The source lattice weight dominates the Euclidean mass denominator on the
centered momentum cube, retaining the exact sine chord constant. -/
theorem centered_pebWeight_lower {μ : ℝ} {x : Gaia} (hx : x ∈ boundsEarth) :
    μ^2+(4/Real.pi^2)*‖x‖^2 ≤ pebWeight (axes (exileE x)) μ := by
  let p := exileE x
  have nav : Nave (axes p) := cradleFront _ hx
  have ht : (2/Real.pi)*flay p ≤ shadeK (axes p) := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (by positivity : (0:ℝ) ≤ 2/Real.pi) (orbit_nonneg p))
      (show 0 ≤ shadeK (axes p) from slug_nonneg _) (by decide : 2 ≠ 0), mul_pow, orbit_sqr, Finset.mul_sum]
    unfold shadeK; rw [slug_sq]
    apply sum_le_sum; intro i _
    rw [← sq_abs (p i), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (real_q_lower (ground_real (axes p)) i (nav i)) 2
  have sq := pow_le_pow_left₀ (mul_nonneg (by positivity) (orbit_nonneg p)) ht 2
  have fl : flay p = ‖x‖ := rfl
  rw [fl, mul_pow] at sq
  unfold pebWeight
  have coef : (2/Real.pi)^2 = 4/Real.pi^2 := by ring
  rw [coef] at sq
  linarith

/-- Absolute normalized integral bounds for the actual source weight on
the centered real torus. The inverse moments shown are h^-2 and h^-6. -/
theorem centered_lattice_weight_bounds {μ : ℝ} (hm : 0 < μ) :
    cartWeight*(∫ x : Gaia in boundsEarth, (pebWeight (axes (exileE x)) μ)⁻¹)
      ≤ Real.pi^2/16 ∧
    cartWeight*(∫ x : Gaia in boundsEarth, ((pebWeight (axes (exileE x)) μ)^3)⁻¹)
      ≤ Real.pi^2/(512*μ^2) := by
  let W (x : Gaia) := pebWeight (axes (exileE x)) μ
  let D (x : Gaia) := μ^2+(4/Real.pi^2)*‖x‖^2
  have dpos (x : Gaia) : 0 < D x := by unfold D; positivity
  have continuousW : Continuous W := by
    have eqn : W = fun x : Gaia =>
        (∑ i : Axis, ‖Complex.exp (Complex.I * (x i:ℂ))-1‖^2)+μ^2 := by
      funext x; unfold W pebWeight shadeK; rw [slug_sq]; rfl
    rw [eqn]; fun_prop
  have comparison (n : ℕ) :
      cartWeight*(∫ x : Gaia in boundsEarth, ((W x)^n)⁻¹) ≤
        cartWeight*(∫ x : Gaia in boundsEarth, ((D x)^n)⁻¹) := by
    have contD : Continuous D := by unfold D; fun_prop
    have int {f : Gaia → ℝ} (h : Continuous f) : IntegrableOn f boundsEarth volume :=
      (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:Gaia) (2*Real.pi))).mono_set
        (fun x hx => earth_bounded x hx)
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (int ((continuousW.pow n).inv₀
      (fun x => pow_ne_zero _ (peb_pos _ hm).ne'))) (int ((contD.pow n).inv₀
      (fun x => pow_ne_zero _ (dpos x).ne'))) earth_meas ?_) cart_weight_pos.le
    intro x hx
    exact (inv_le_inv₀ (pow_pos (peb_pos _ hm) _) (pow_pos (dpos x) _)).mpr
      (pow_le_pow_left₀ (dpos x).le (centered_pebWeight_lower hx) n)
  obtain ⟨h1,h3⟩ := radial_weight_bounds hm
  have firstMoment := comparison 1
  simp only [pow_one] at firstMoment
  exact ⟨firstMoment.trans h1, (comparison 3).trans h3⟩

#print axioms centered_lattice_weight_bounds
#print axioms radial_weight_bounds
end YM.OctoberShell
