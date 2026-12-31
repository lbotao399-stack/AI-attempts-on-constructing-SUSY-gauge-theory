import TargetReconstruction.FluxInputs.SmearProfile

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex Paper
open scoped Topology ContDiff SchwartzMap
noncomputable section

section
variable {E : Type} [TopologicalSpace E] [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)]
  {f : E → ℂ} {F G H : E → ℂ}

/-- A continuous kernel smeared in a compactly supported variable is continuous. -/
theorem averaged_cont {Y : Type} [TopologicalSpace Y] {K : Y → E → ℂ}
    (cf : Continuous f) (kf : HasCompactSupport f) (d : Continuous (Function.uncurry K)) :
    Continuous (fun y => ∫ x, f x * K y x) := by
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support kf ((cf.comp continuous_snd).mul d).continuousOn ?_
  intro y x _ hx
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The integral of a uniformly bounded difference costs the absolute integral of its weight. -/
theorem average_bound [T2Space E] (cf : Continuous f) (kf : HasCompactSupport f)
    (dF : Continuous F) (dG : Continuous G) (dH : Continuous H)
    {a : ℝ} (bound : ∀ x, f x ≠ 0 → ‖F x - G x - H x‖ ≤ a) :
    ‖(∫ x, f x * F x) - (∫ x, f x * G x) - (∫ x, f x * H x)‖ ≤ (∫ x, ‖f x‖) * a := by
  have ig {p : E → ℂ} (d : Continuous p) : Integrable (fun x => f x * p x) :=
    (cf.mul d).integrable_of_hasCompactSupport kf.mul_right
  have dif : Integrable (fun x => f x * F x - f x * G x) volume := (ig dF).sub (ig dG)
  rw [← integral_sub (ig dF) (ig dG), ← integral_sub dif (ig dH), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((cf.integrable_of_hasCompactSupport kf).norm.mul_const a)
    (Eventually.of_forall fun x => ?_)
  by_cases h : f x = 0
  · simp [h]
  · rw [← mul_sub, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (bound x h) (norm_nonneg _)

end

variable {τ : ℝ} {h f : Test} {t : ℝ → ℝ} {b : X → ℝ}

/-- The spatially smeared kernel varies continuously with time. -/
theorem slice_cont (db : Continuous b) (kb : HasCompactSupport b)
    {F : Space → ℂ} (dF : Continuous F) :
    Continuous (fun s => ∫ ξ, (b ξ : ℂ) * F (join s ξ)) :=
  averaged_cont (K := fun s ξ => F (join s ξ)) (continuous_ofReal.comp db)
    (kb.comp_left (g := Complex.ofReal) ofReal_zero) (dF.comp join_smooth.continuous)

/-- Integrating the spatial jump in time retains its error bound up to a fixed factor. -/
theorem time_bound (ch : HasCompactSupport h)
    (dt : Continuous t) (ht : ∀ s, τ < |s| → t s = 0) (it : ∫ s, t s = 1)
    (db : Continuous b) (kb : HasCompactSupport b)
    (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc)
    {F G : Space → ℂ} (dF : Continuous F) (dG : Continuous G)
    {u : ℂ} {a : ℝ} (bound : ∀ s : ℝ, |s| ≤ τ →
      ‖(∫ ξ, (b ξ : ℂ) * F (join s ξ)) - (∫ ξ, (b ξ : ℂ) * G (join s ξ)) - u‖ ≤ a) :
    ‖(∫ x, h x * F x) - (∫ x, h x * G x) - u‖ ≤ (∫ s, ‖(t s : ℂ)‖) * a := by
  have h1 := average_bound (continuous_ofReal.comp dt)
    ((time_compact ht).comp_left (g := Complex.ofReal) ofReal_zero)
    (slice_cont db kb dF) (slice_cont db kb dG) (continuous_const (y := u)) (a := a)
    (fun s hs => bound s (le_of_not_gt fun h' => hs (by simp [ht s h'])))
  rw [split_profile ch e dF, split_profile ch e dG]
  simpa only [Function.comp_def, integral_mul_const, integral_complex_ofReal, it, ofReal_one, one_mul] using h1

/-- Integrate the current variable first in either order of the two fields. -/
theorem swap_left (ch : HasCompactSupport h) (cf : HasCompactSupport f)
    {F : Space → Space → ℂ} (dF : Continuous (Function.uncurry F)) :
    (∫ x, ∫ y, h x * f y * F x y) = ∫ y, f y * ∫ x, h x * F x y := by
  have d : Continuous (Function.uncurry fun x y => h x * f y * F x y) :=
    ((h.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)).mul dF
  have k : HasCompactSupport (Function.uncurry fun x y => h x * f y * F x y) := by
    refine HasCompactSupport.intro (IsCompact.prod ch cf) fun p hp => ?_
    by_cases a : p.1 ∈ tsupport h
    · have b : p.2 ∉ tsupport f := fun b => hp ⟨a,b⟩
      simp [Function.uncurry,image_eq_zero_of_notMem_tsupport b]
    · simp [Function.uncurry,image_eq_zero_of_notMem_tsupport a]
  rw [integral_integral_swap_of_hasCompactSupport d k]
  simp only [mul_comm (h _), mul_assoc, integral_const_mul]

/-- Smearing a uniform jump leaves an error bounded by a constant times the spacing. -/
theorem double_bound (ch : HasCompactSupport h) (cf : HasCompactSupport f)
    (dt : Continuous t) (ht : ∀ s, τ < |s| → t s = 0) (it : ∫ s, t s = 1)
    (db : Continuous b) (kb : HasCompactSupport b)
    (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc)
    {F G : Space → Space → ℂ} {H : Space → ℂ}
    (dF : Continuous (Function.uncurry F)) (dG : Continuous (Function.uncurry G)) (dH : Continuous H)
    {a : ℝ} (bound : ∀ y ∈ tsupport f, ∀ s : ℝ, |s| ≤ τ →
      ‖(∫ ξ, (b ξ : ℂ) * F (join s ξ) y) - (∫ ξ, (b ξ : ℂ) * G y (join s ξ)) - H y‖ ≤ a) :
    ‖(∫ x, ∫ y, h x * f y * F x y) - (∫ y, ∫ x, f y * h x * G y x) -
      (∫ y, f y * H y)‖ ≤ (∫ y, ‖f y‖) * ((∫ s, ‖(t s : ℂ)‖) * a) := by
  rw [swap_left ch cf dF]
  have eq (y) : (∫ x, f y * h x * G y x) = f y * ∫ x, h x * G y x := by
    simp only [mul_assoc, integral_const_mul]
  simp_rw [eq]
  refine average_bound f.continuous cf
    (averaged_cont (K := fun y x => F x y) h.continuous ch (dF.comp continuous_swap))
    (averaged_cont h.continuous ch dG) dH fun y hy => ?_
  exact time_bound ch dt ht it db kb e (F := fun x => F x y) (G := G y)
    (dF.comp (continuous_id.prodMk continuous_const)) (dG.comp (continuous_const.prodMk continuous_id))
    (bound y (subset_tsupport _ hy))

end
end TargetReconstruction.Flux.Smear
