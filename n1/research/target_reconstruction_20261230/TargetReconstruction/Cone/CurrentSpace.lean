import TargetReconstruction.Cone.CurrentPlan

/-! The quadratic estimate for the autocorrelation and the spatial decomposition. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {f g l b φ : Profile}

theorem cv_comm (f g : Profile) : cv f g = cv g f := by
  funext x
  rw [cv, convolution_mul_swap, cv, convolution_mul]
  simp_rw [mul_comm]

theorem cv_assoc (hf : Bump f) (hg : Bump g) (hl : Bump l) :
    cv (cv f g) l = cv f (cv g l) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  funext x
  refine convolution_assoc L L L L mul_assoc (integ hf).aestronglyMeasurable
    (integ hg).aestronglyMeasurable (integ hl).aestronglyMeasurable
    (Eventually.of_forall (hg.2.convolutionExists_right L (integ hf).locallyIntegrable hg.1.continuous))
    (Eventually.of_forall (hl.2.norm.convolutionExists_right L (integ hg).norm.locallyIntegrable hl.1.continuous.norm)) ?_
  exact hf.2.norm.convolutionExists_left L hf.1.continuous.norm
    ((integ hg).norm.integrable_convolution L (integ hl).norm).locallyIntegrable x

theorem cv_congr (f g : Profile) :
    (fun x => cv f g (-x)) = cv (fun x => f (-x)) (fun x => g (-x)) := by
  funext x
  rw [cv, convolution_mul, ← integral_neg_eq_self _ volume, cv, convolution_mul]
  simp [sub_eq_add_neg,add_comm]

theorem auto_cv (hf : Bump f) (hg : Bump g) : auto (cv f g) = cv (auto f) (auto g) := by
  let F := fun x => f (-x)
  let G := fun x => g (-x)
  have hF : Bump F := bump_neg hf
  have hG : Bump G := bump_neg hg
  unfold auto
  rw [cv_congr, cv_assoc hF hG (bump_cv hf hg), ← cv_assoc hG hf hg, cv_comm G f,
    cv_assoc hf hG hg, cv_assoc hF hf (bump_cv hG hg)]

theorem auto_even (f : Profile) (x : E) : auto f (-x) = auto f x := by
  rw [auto, cv, convolution_mul, convolution_mul_swap, ← integral_neg_eq_self (fun y => f (-y) * f (-x-y)) volume]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp [sub_eq_add_neg,add_comm,mul_comm]

def dil (R : ℝ) (f : Profile) := fun x => f (R⁻¹ • x)

theorem dil_bump (hf : Bump f) {R : ℝ} (hr : 0 < R) : Bump (dil R f) :=
  ⟨hf.1.comp (by fun_prop), hf.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hr.ne'))⟩

theorem auto_dil (f : Profile) {R : ℝ} (hr : 0 < R) (x : E) :
    auto (dil R f) x = R^3 * auto f (R⁻¹ • x) := by
  have e := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => f (-y) * f (R⁻¹ • x - y)) hr.le
  simp only [show Module.finrank ℝ E = 3 by simp [E], smul_eq_mul] at e
  rw [← show (∫ y, f (-y) * f (R⁻¹ • x - y)) = auto f (R⁻¹ • x) from rfl, ← e]
  simp only [auto, cv, convolution_mul, dil, smul_neg, smul_sub]

theorem auto_wide (hb : Bump b) (hf : Bump φ) {R : ℕ} (hr : 0 < (R:ℝ)) :
    auto (wide b φ R) = cv (auto (dil R φ)) (auto b) := by
  have e : wide b φ R = cv (dil R φ) b := by
    ext x
    unfold wide
    rw [cv, convolution_mul]
    simp_rw [dil, mul_comm (b _)]
  rw [e, auto_cv (dil_bump hf hr) hb]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}

theorem lip_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : X, ‖g y - g 0‖ ≤ C * ‖y‖ := by
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0), fun y => ?_⟩
  have z := (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (𝕜 := ℝ) (fun x _ => hc.differentiable (by simp) x)
    (fun x _ => hC x) (Set.mem_univ 0) (Set.mem_univ y)
  rw [sub_zero] at z
  exact z

theorem grad (hf : Bump a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : X,
    ‖fderiv ℝ a y - fderiv ℝ a 0‖ ≤ C * ‖y‖ :=
  lip_zero (hf.1.fderiv_right (by simp)) (hf.2.fderiv ℝ)

theorem remainder (hf : Bump a) {C : ℝ} (cp : 0 ≤ C)
    (b : ∀ y, ‖fderiv ℝ a y - fderiv ℝ a 0‖ ≤ C * ‖y‖) (x : X) :
    ‖a x - a 0 - fderiv ℝ a 0 x‖ ≤ C * ‖x‖ ^ 2 := by
  have e := (convex_closedBall (0 : X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := a) (φ := fderiv ℝ a 0) (C := C * ‖x‖)
    (fun y _ => hf.1.differentiable (by simp) y)
    (fun y hy => (b y).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) cp))
    (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.mpr (le_refl ‖x‖))
  rw [sub_zero,mul_assoc,← sq] at e
  exact e

theorem cancel {a b c : ℝ} (h : ‖a-b‖ ≤ c) (g : ‖a - -b‖ ≤ c) : ‖a‖ ≤ c := by
  rw [Real.norm_eq_abs, abs_le] at h g ⊢
  constructor <;> linarith

/-- Evenness cancels the linear Taylor term. -/
theorem quadratic (hf : Bump a) (he : ∀ x, a (-x) = a x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖a x - a 0‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨C,hc,b⟩ := grad hf
  refine ⟨C,hc,fun x => cancel (remainder hf hc b x) ?_⟩
  have m := remainder hf hc b (-x)
  rw [he, map_neg, norm_neg] at m
  exact m

theorem auto_size (f : Profile) {R : ℝ} (hr : 0 < R) :
    size (auto (dil R f)) = size (auto f) * R^6 := by
  unfold size
  simp_rw [auto_dil f hr, norm_mul, Real.norm_eq_abs (R^3), abs_of_pos (pow_pos hr 3)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖auto f x‖) hr.le, show Module.finrank ℝ E = 3 by simp [E], smul_eq_mul]
  ring

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {b φ m l β : Profile}

theorem pieces (hl : Bump l) (hm : Bump m) (hb : Bump β) :
    cv l β = cv (fun x => (l x - l 0)*m x) β + (l 0) • cv m β +
      cv (fun x => l x * (1 - m x)) β := by
  funext x
  let F := fun y => (l y - l 0)*m y
  let U := fun y => l y * (1 - m y)
  have hF : Bump F := ⟨(hl.1.sub contDiff_const).mul hm.1, hm.2.mul_left⟩
  have hU : Bump U := ⟨hl.1.mul (contDiff_const.sub hm.1), hl.2.mul_right⟩
  have hi (f : Profile) (hf : Bump f) : Integrable (fun y => f y * β (x-y)) :=
    hb.2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (integ hf).locallyIntegrable hb.1.continuous x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cv, convolution_mul]
  have ij : Integrable (fun y => F y * β (x-y) + l 0 * (m y * β (x-y))) := (hi F hF).add ((hi m hm).const_mul _)
  rw [← integral_const_mul, ← integral_add (hi F hF) ((hi m hm).const_mul _),
    ← integral_add ij (hi U hU)]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp [F,U]; ring)

theorem cutoff (hb : Bump β) :
    ∃ (m : Profile) (A : ℝ), Bump m ∧ (∀ x, m x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x, m x ≠ 0 → ‖x‖ ≤ A) ∧ Flat (cv m β) ∧
      ∀ l : Profile, Far (cv (fun x => l x * (1-m x)) β) := by
  obtain ⟨B,hB⟩ := hb.2.isCompact.isBounded.subset_closedBall 0
  let M : ContDiffBump (0 : E) := ⟨1+|B|,2+|B|,by positivity, by linarith⟩
  have hm (x y : E) (hx : ‖x‖ < 1) (hy : β y ≠ 0) : M (x-y) = 1 := by
    have hy' := mem_closedBall_zero_iff.mp (hB (subset_tsupport _ hy))
    apply M.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    change ‖x-y‖ ≤ 1+|B|
    linarith [norm_sub_le x y, le_abs_self B]
  have he (x : E) (hx : ‖x‖ < 1) : cv M β x = ∫ y, β y := by
    rw [cv, convolution_mul_swap]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases hy : β y = 0
      · simp [hy]
      simp [hm x y hx hy])
  refine ⟨M, M.rOut, ⟨M.contDiff,M.hasCompactSupport⟩, fun x => ⟨M.nonneg, M.le_one⟩,
    fun x hx => le_of_not_gt (fun h => hx (M.zero_of_le_dist (by rw [dist_zero_right]; exact h.le))), ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (0 : E) zero_lt_one] with x hx
    exact (he x (mem_ball_zero_iff.mp hx)).trans (he 0 (by simp)).symm
  · intro l x hx
    rw [cv, convolution_mul_swap]
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) (Eventually.of_forall fun y => ?_)).trans (by simp)
    by_cases hy : β y = 0
    · simp [hy]
    simp [hm x y hx hy]

theorem local_size (hm : Bump m) {A : ℝ} (ha : ∀ x, m x ≠ 0 → ‖x‖ ≤ A)
    {C : ℝ} (hc : 0 ≤ C) (hq : ∀ x, ‖auto φ x - auto φ 0‖ ≤ C * ‖x‖ ^ 2)
    {R : ℝ} (hr : 0 < R) (hf : Bump φ) :
    let l := auto (dil R φ)
    size (fun x => (l x - l 0)*m x) ≤ C*A^2*size m * R := by
  intro l
  have hl : Bump l := bump_auto (dil_bump hf hr)
  have hi : Bump (fun x => (l x - l 0)*m x) :=
    ⟨(hl.1.sub contDiff_const).mul hm.1, hm.2.mul_left⟩
  unfold size
  rw [mul_right_comm (C * A ^ 2), ← integral_const_mul]
  refine integral_mono (integ hi).norm ((integ hm).norm.const_mul _) fun x => ?_
  rw [norm_mul]
  by_cases hx : m x = 0
  · simp [hx]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [l, auto_dil φ hr, smul_zero, ← mul_sub, norm_mul, Real.norm_eq_abs (R^3),
    abs_of_pos (pow_pos hr _)]
  refine (mul_le_mul_of_nonneg_left (hq _) (pow_nonneg hr.le 3)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc
    _ = C * ‖x‖ ^ 2 * R := by field_simp
    _ ≤ _ := by have := ha x hx; gcongr

/-- Factor the autocorrelation and split at a fixed distance in the translation variable. -/
theorem split (hb : Bump b) (hf : Bump φ) : Split b φ := by
  have hβ := bump_auto hb
  obtain ⟨m,A,hm,hm',ha,hflat,hfar⟩ := cutoff hβ
  obtain ⟨C,hc,hq⟩ := quadratic (bump_auto hf) (auto_even φ)
  have sm := size_nn m
  have sp := size_nn (auto φ)
  have sb := size_nn (auto b)
  refine ⟨cv m (auto b), max (C*A^2*size m) (max |auto φ 0| (size (auto φ) * size (auto b))),
    bump_cv hm hβ, hflat, le_max_of_le_left (by positivity), fun R hR => ?_⟩
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := by linarith
  let l := auto (dil R φ)
  have hl : Bump l := bump_auto (dil_bump hf hp)
  let U := fun x => l x * (1-m x)
  have hu : Bump U := ⟨hl.1.mul (contDiff_const.sub hm.1), hl.2.mul_right⟩
  refine ⟨fun x => (l x - l 0)*m x, cv U (auto b), l 0,
    ⟨(hl.1.sub contDiff_const).mul hm.1, hm.2.mul_left⟩, bump_cv hu hβ, hfar l, ?_, ?_, ?_, ?_⟩
  · exact (local_size hm ha hc hq hp hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · simp only [l,auto_dil φ hp,smul_zero,abs_mul,abs_pow,abs_of_pos hp]
    rw [mul_comm]
    exact mul_le_mul (le_max_of_le_right (le_max_left _ _))
      (pow_le_pow_right₀ hr (by decide : 3 ≤ 6)) (by positivity) (le_max_of_le_left (by positivity))
  · have hu' : size U ≤ size l := by
      refine integral_mono (integ hu).norm (integ hl).norm fun x => ?_
      unfold U
      rw [norm_mul, Real.norm_eq_abs (1-m x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr (by
        obtain ⟨a,b⟩ := hm' x; constructor <;> linarith))
    refine (cv_size hu hβ).trans ((mul_le_mul_of_nonneg_right hu' sb).trans ?_)
    rw [show size l = _ from auto_size φ hp, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)
  · rw [auto_wide hb hf hp]
    exact pieces hl hm hβ

end
end TargetReconstruction.Cone.Current
