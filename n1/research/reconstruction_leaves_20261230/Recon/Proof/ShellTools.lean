import Recon.Stmt.Free

/-!
# Tools for the shell: the derivatives `dy`, the radial profile of `cut`, and the formula and support of `dcut`
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open scoped RealInnerProductSpace

namespace Recon.Free

/-! ## The derivative `dy` -/

/-- `∂/∂y_α` as a linear function of the differential. -/
def dv (α : Fin 2) (L : E4 →L[ℝ] ℂ) : ℂ :=
  ![-(L (EuclideanSpace.single 2 1) + I * L (EuclideanSpace.single 3 1)) / 2,
    (L (EuclideanSpace.single 0 1) + I * L (EuclideanSpace.single 1 1)) / 2] α

theorem dy_eq (α f u) : dy α f u = dv α (fderiv ℝ f u) := rfl
theorem dv_add (α L L') : dv α (L + L') = dv α L + dv α L' := by fin_cases α <;> simp [dv] <;> ring
theorem dv_smul (α) (c : ℂ) (L) : dv α (c • L) = c * dv α L := by fin_cases α <;> simp [dv] <;> ring
theorem dv_zero (α) : dv α 0 = 0 := by fin_cases α <;> simp [dv]

variable {f g : E4 → ℂ} {u : E4} {α : Fin 2}

theorem dy_of (h : HasFDerivAt f L u) : dy α f u = dv α L := by rw [dy_eq, h.fderiv]
theorem dy_mul (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    dy α (fun v => f v * g v) u = dy α f u * g u + f u * dy α g u := by
  rw [dy_of (hf.hasFDerivAt.mul hg.hasFDerivAt), dv_add, dv_smul, dv_smul, dy_eq, dy_eq]; ring
theorem dy_add (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    dy α (fun v => f v + g v) u = dy α f u + dy α g u := by rw [dy_of (hf.hasFDerivAt.add hg.hasFDerivAt), dv_add]; rfl
theorem dy_const (c : ℂ) : dy α (fun _ => c) u = 0 := by rw [dy_of (hasFDerivAt_const c u), dv_zero]
theorem dy_congr (h : f =ᶠ[nhds u] g) : dy α f u = dy α g u := by rw [dy_eq, dy_eq, h.fderiv_eq]

theorem dy_smooth_at (h : ContDiffAt ℝ (⊤ : ℕ∞) f u) : ContDiffAt ℝ (⊤ : ℕ∞) (dy α f) u := by
  have d (v : E4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => fderiv ℝ f u v) u := (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  fin_cases α
  · exact ((d _).add (contDiffAt_const.mul (d _))).neg.div_const 2
  · exact ((d _).add (contDiffAt_const.mul (d _))).div_const 2
theorem dy_smooth (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (dy α f) :=
  contDiff_iff_contDiffAt.2 fun _ => dy_smooth_at h.contDiffAt

/-- The two derivatives commute. -/
theorem dy_comm (h : ContDiff ℝ (⊤ : ℕ∞) f) (u) : dy 0 (dy 1 f) u = dy 1 (dy 0 f) u := by
  have s (a b : E4) : fderiv ℝ (fderiv ℝ f) u a b = fderiv ℝ (fderiv ℝ f) u b a :=
    (h.contDiffAt (x := u)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))) a b
  have d : DifferentiableAt ℝ (fderiv ℝ f) u := ((h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) u
  have e (v : E4) : HasFDerivAt (fun u => fderiv ℝ f u v) ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) u)) u :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp u d.hasFDerivAt
  have h₁ : HasFDerivAt (dy 1 f) _ u := (((e (EuclideanSpace.single 0 1)).add ((e (EuclideanSpace.single 1 1)).const_mul I)).mul_const (2⁻¹ : ℂ))
  have h₀ : HasFDerivAt (dy 0 f) _ u := (((e (EuclideanSpace.single 2 1)).add ((e (EuclideanSpace.single 3 1)).const_mul I)).neg.mul_const (2⁻¹ : ℂ))
  rw [dy_of h₁, dy_of h₀]
  simp only [dv, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [s (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1), s (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1),
    s (EuclideanSpace.single 3 1) (EuclideanSpace.single 0 1), s (EuclideanSpace.single 3 1) (EuclideanSpace.single 1 1)]
  ring

/-- The integral of a derivative of a smooth function with compact support is zero. -/
theorem integral_dy (h : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : Integrable (dy α f) ∧ ∫ u, dy α f u = 0 := by
  have c (v : E4) : Integrable fun u => fderiv ℝ f u v :=
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono' fun x hx => subset_closure fun e => hx (by simp only [e]; rfl))
  have z (v : E4) : ∫ u, fderiv ℝ f u v = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E4)) (f := fun _ => (1 : ℂ))
      (g := f) (v := v) (by simp) (by simpa using c v)
      (by simpa using h.continuous.integrable_of_hasCompactSupport hc) (differentiable_const _) (h.differentiable (by simp))
    simpa using this
  fin_cases α
  · refine ⟨((c _).add ((c _).const_mul I)).neg.div_const 2, ?_⟩
    change ∫ u, -(fderiv ℝ f u _ + I * fderiv ℝ f u _) / 2 = 0
    rw [integral_div, integral_neg, integral_add (c _) ((c _).const_mul I), integral_const_mul, z, z]; simp
  · refine ⟨((c _).add ((c _).const_mul I)).div_const 2, ?_⟩
    change ∫ u, (fderiv ℝ f u _ + I * fderiv ℝ f u _) / 2 = 0
    rw [integral_div, integral_add (c _) ((c _).const_mul I), integral_const_mul, z, z]; simp

/-! ## The coordinates `z` -/

/-- A complex combination of two coordinates, with its differential. -/
theorem pair_deriv (i j : Fin 4) (c : ℂ) (u : E4) : HasFDerivAt (fun u : E4 => (u i : ℂ) + u j * c)
    (ofRealCLM.comp (EuclideanSpace.proj i) + c • ofRealCLM.comp (EuclideanSpace.proj j) : E4 →L[ℝ] ℂ) u :=
  (ofRealCLM.comp (EuclideanSpace.proj i)).hasFDerivAt.add ((ofRealCLM.comp (EuclideanSpace.proj j)).hasFDerivAt.mul_const c)
theorem pair_smooth (i j : Fin 4) (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) fun u : E4 => (u i : ℂ) + u j * c :=
  (ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.add ((ofRealCLM.comp (EuclideanSpace.proj j)).contDiff.mul contDiff_const)

theorem z_smooth (β : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun u => z u β := by fin_cases β <;> exact pair_smooth _ _ _
theorem conj_smooth (β : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun u => starRingEnd ℂ (z u β) := conjCLE.contDiff.comp (z_smooth β)
theorem dy_z (α β u) : dy α (fun u => z u β) u = 0 := by
  fin_cases β
  · refine (dy_of (pair_deriv 0 1 I u)).trans ?_
    fin_cases α <;> simp [dv, EuclideanSpace.single_apply]
  · refine (dy_of (pair_deriv 2 3 I u)).trans ?_
    fin_cases α <;> simp [dv, EuclideanSpace.single_apply]
/-- `∂/∂y₀ = -∂/∂z̄₁`, `∂/∂y₁ = ∂/∂z̄₀`. -/
theorem dy_conj (α β u) : dy α (fun u => starRingEnd ℂ (z u β)) u = !![0, -1; 1, 0] α β := by
  have e (i j : Fin 4) : (fun u : E4 => starRingEnd ℂ ((u i : ℂ) + u j * I)) = fun u : E4 => (u i : ℂ) + u j * (-I) := by funext u; simp
  fin_cases β
  · refine (congrArg (dy α · u) (e 0 1)).trans ((dy_of (pair_deriv 0 1 (-I) u)).trans ?_)
    fin_cases α <;> simp [dv, EuclideanSpace.single_apply]
  · refine (congrArg (dy α · u) (e 2 3)).trans ((dy_of (pair_deriv 2 3 (-I) u)).trans ?_)
    fin_cases α <;> simp [dv, EuclideanSpace.single_apply]

/-- Polynomials in `z` are smooth and annihilated by `dy`. -/
theorem eval_smooth (p : MvPolynomial (Fin 2) ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun u => p.eval (z u)) ∧ ∀ α u, dy α (fun u => p.eval (z u)) u = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact ⟨contDiff_const, fun α u => dy_const a⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨hp.1.add hq.1, fun α u => ?_⟩
    rw [dy_add (hp.1.differentiable (by simp) u) (hq.1.differentiable (by simp) u), hp.2, hq.2, add_zero]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨hp.1.mul (z_smooth i), fun α u => ?_⟩
    rw [dy_mul (hp.1.differentiable (by simp) u) ((z_smooth i).differentiable (by simp) u), hp.2, dy_z]; ring

theorem normSq_z (u : E4) : z u 0 * starRingEnd ℂ (z u 0) + z u 1 * starRingEnd ℂ (z u 1) = (‖u‖ : ℂ) ^ 2 := by
  rw [← ofReal_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_four]
  simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, conj_ofReal, conj_I, Real.norm_eq_abs, sq_abs]
  push_cast
  linear_combination (-(u 1 : ℂ) ^ 2 - (u 3 : ℂ) ^ 2) * I_sq

/-! ## The radial profile -/

/-- The cutoff on a ray. -/
def prof (s : ℝ) : ℝ := cut (s • EuclideanSpace.single 0 1)

variable (C : Cut)
include C

theorem cut_prof (u : E4) : cut u = prof ‖u‖ := by
  have h : ‖u‖ = ‖‖u‖ • (EuclideanSpace.single 0 1 : E4)‖ := by simp [norm_smul]
  rw [prof, ← Submodule.reflection_sub h, C.radial]

theorem prof_smooth : ContDiff ℝ (⊤ : ℕ∞) prof := C.smooth.comp (contDiff_id.smul contDiff_const)
theorem prof_one {s : ℝ} (h : |s| ≤ 1) : prof s = 1 := C.one _ (by simpa [norm_smul] using h)
theorem prof_zero {s : ℝ} (h : 4 ≤ |s|) : prof s = 0 := C.zero _ (by simpa [norm_smul] using h)
theorem prof_compact : HasCompactSupport prof :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun s hs => prof_zero C (by simpa using (not_le.1 (by simpa using hs)).le)
theorem prof_integral : ∫ s in Set.Ioi (0 : ℝ), deriv prof s = -1 := by
  rw [(prof_compact C).integral_Ioi_deriv_eq ((prof_smooth C).of_le (by simp)), prof_one C (by simp)]

omit C in
/-- `dcut` is the derivative `dy` of `cut`. -/
theorem dcut_eq (hu : DifferentiableAt ℝ cut u) : dcut α u = dy α (fun u => (cut u : ℂ)) u := by
  have h : HasFDerivAt (fun u => (cut u : ℂ)) (ofRealCLM.comp (fderiv ℝ cut u)) u := ofRealCLM.hasFDerivAt.comp u hu.hasFDerivAt
  rw [dy_of h]; rfl
theorem dcut_dy (α) : dcut α = dy α fun u => (cut u : ℂ) := funext fun u => dcut_eq (C.smooth.differentiable (by simp) u)
theorem ccut_smooth : ContDiff ℝ (⊤ : ℕ∞) fun u => (cut u : ℂ) := ofRealCLM.contDiff.comp C.smooth
theorem ccut_compact : HasCompactSupport fun u => (cut u : ℂ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E4) 4) fun u hu => by
    rw [C.zero _ (by simpa using (not_le.1 (by simpa using hu)).le), ofReal_zero]
theorem dcut_smooth (α) : ContDiff ℝ (⊤ : ℕ∞) (dcut α) := dcut_dy C α ▸ dy_smooth (ccut_smooth C)

theorem dcut_near (α) (h : ‖u‖ < 1) : dcut α u = 0 := by
  rw [dcut_dy C, dy_congr (g := fun _ => 1), dy_const]
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
  rw [C.one _ (le_of_lt hv), ofReal_one]
theorem dcut_far (α) (h : 4 < ‖u‖) : dcut α u = 0 := by
  rw [dcut_dy C, dy_congr (g := fun _ => 0), dy_const]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with v hv
  rw [C.zero _ (le_of_lt hv), ofReal_zero]
theorem dcut_compact (α) : HasCompactSupport (dcut α) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E4) 4) fun u hu => dcut_far C α (by simpa using hu)

/-- A function that is smooth away from zero, times `dcut`, is smooth, so it is integrable. -/
theorem dcut_mul_smooth (α) {H : E4 → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ) : ContDiff ℝ (⊤ : ℕ∞) fun u => dcut α u * H u := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖ < 1 by simp [hu])] with v hv
    rw [dcut_near C α hv, zero_mul]
  · exact (dcut_smooth C α).contDiffAt.mul (h.contDiffAt (isOpen_compl_singleton.mem_nhds hu))
theorem dcut_mul_integrable (α) {H : E4 → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ) : Integrable fun u => dcut α u * H u :=
  (dcut_mul_smooth C α h).continuous.integrable_of_hasCompactSupport (dcut_compact C α).mul_right

/-- The differential of the cutoff. -/
theorem cut_deriv (hu : u ≠ 0) (v : E4) : fderiv ℝ cut u v = deriv prof ‖u‖ / ‖u‖ * ⟪u, v⟫ := by
  obtain ⟨N, hN⟩ : ∃ N, HasFDerivAt (fun x : E4 => ‖x‖) N u := ⟨_, ((contDiffAt_norm ℝ (n := 1) hu).differentiableAt le_rfl).hasFDerivAt⟩
  have e : (2 : ℝ) * ⟪u, v⟫ = ‖u‖ * N v + ‖u‖ * N v := by
    have h₂ : HasFDerivAt (fun x : E4 => ‖x‖ ^ 2) (‖u‖ • N + ‖u‖ • N) u := by simpa only [sq] using hN.mul hN
    simpa using congrArg (· v) ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.unique h₂)
  have hP := (((prof_smooth C).differentiable (by simp)) ‖u‖).hasDerivAt.comp_hasFDerivAt u hN
  have hc : cut = prof ∘ fun x : E4 => ‖x‖ := funext (cut_prof C)
  have n : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [hc, hP.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, show ⟪u, v⟫ = ‖u‖ * N v by linarith]
  field_simp; ring

/-- **The formula for `dcut`** through the radial profile. It holds at `0` also. -/
theorem dcut_radial (u : E4) : dcut 0 u = -(z u 1 * (deriv prof ‖u‖ / (2 * ‖u‖) : ℝ)) ∧ dcut 1 u = z u 0 * (deriv prof ‖u‖ / (2 * ‖u‖) : ℝ) := by
  by_cases hu : u = 0
  · rw [dcut_near C 0 (by simp [hu]), dcut_near C 1 (by simp [hu])]; simp [hu, z]
  have n : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have d (i : Fin 4) : fderiv ℝ cut u (EuclideanSpace.single i 1) = deriv prof ‖u‖ / ‖u‖ * u i := by
    rw [cut_deriv C hu, EuclideanSpace.inner_single_right]; simp
  constructor <;> simp only [dcut, Matrix.cons_val_zero, Matrix.cons_val_one, d, z] <;> push_cast <;> field_simp <;> ring

/-- The combination of `Sphere` depends on the norm only. -/
theorem dcut_shell (u : E4) : dcut 0 u * starRingEnd ℂ (z u 1) - dcut 1 u * starRingEnd ℂ (z u 0) = (-(‖u‖ * deriv prof ‖u‖) / 2 : ℝ) := by
  have h := dcut_radial C u
  by_cases hu : u = 0
  · rw [h.1, h.2]; simp [hu, z]
  have n : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have e := normSq_z u
  rw [h.1, h.2]
  push_cast
  field_simp
  linear_combination -(4 * ‖u‖ : ℂ) * ((deriv prof ‖u‖ : ℝ) : ℂ) * e

end Recon.Free
