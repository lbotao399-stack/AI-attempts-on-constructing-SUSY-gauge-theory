import TargetReconstruction.Rotation.CircleFourier

/-! # Continuation of a cone transform on an arc -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate Real
noncomputable section
namespace Arc


def Good (M : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ F C, Patch f (strip 0) F ∧ ∀ z ∈ strip 0, ‖F z‖ ≤ C * Real.exp (M * |z.im|)

structure Curve (x : ℝ → Space) (i j : Fin 4) (r d : ℝ) : Prop where
  ne : i ≠ j
  pos : 0 < r
  size : |d| = r
  fst : ∀ t, x t i = r * Real.cos t
  snd : ∀ t, x t j = d * Real.sin t
  fixed : ∀ l, l ≠ i → l ≠ j → ∀ t, x t l = x 0 l

private lemma integral_diff (m : Measure Space) [IsFiniteMeasure m] (U : Set ℂ) (ho : IsOpen U)
    (g : ℂ → Space → ℂ) (hc : Continuous (Function.uncurry g))
    (hd : ∀ q, Differentiable ℂ (fun z => g z q))
    (hb : ∀ᵐ q ∂m, ∀ z ∈ U, ‖g z q‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => ∫ q, g z q ∂m) U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hr' := half_pos hr
  let D := fun w q => deriv (fun u => g u q) w
  have hc' (w : ℂ) : AEStronglyMeasurable (g w) m :=
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (D z) m := by
    have h := measurable_deriv_with_param (f := fun q w => g w q) (hc.comp continuous_swap)
    exact (h.comp measurable_prodMk_right).aestronglyMeasurable
  have hb' : ∀ᵐ q ∂m, ∀ w ∈ Metric.ball z (r/2), ‖D w q‖ ≤ 1 / (r/2) := by
    filter_upwards [hb] with q hq w hw
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr' (hd q).diffContOnCl
    intro u hu
    apply hq u (hsub _)
    rw [Metric.mem_closedBall]
    calc
      dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
      _ ≤ r := by linarith [Metric.mem_sphere.mp hu, Metric.mem_ball.mp hw]
  have hi := Integrable.of_bound (hc' z) 1 (hb.mono fun q h => h z hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := D)
    (Metric.ball_mem_nhds z hr') (Eventually.of_forall hc') hi hm hb' (integrable_const _)
    (Eventually.of_forall fun q w _ => (hd q w).hasDerivAt)).2.differentiableAt.differentiableWithinAt

private def kernel (s r d : ℝ) (j : Fin 4) (x : Space) (z : ℂ) (q : Space) :=
  cexp (-((r * cos z - s) * q 3) + I *
    ((∑ l ∈ Finset.univ.erase 3, x l * q l : ℝ) + d * sin z * q j))

private lemma kernel_real {x i r d} (h : Curve x 3 i r d) (s t : ℝ) (q : Space) :
    kernel s r d i (x 0) t q = weight 3 (x t 3 - s) (x t) q := by
  have e : (∑ l ∈ Finset.univ.erase 3, x t l * q l) =
      (∑ l ∈ Finset.univ.erase 3, x 0 l * q l) + d * Real.sin t * q i := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [h.snd]
    · intro l hl hli
      rw [h.fixed l (Finset.mem_erase.mp hl).1 hli t, sub_self]
    · simp [h.ne.symm]
  unfold kernel weight
  rw [e, h.fst]
  push_cast
  rfl

private lemma parts (z : ℂ) :
    (cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (sin z).im = Real.cos z.re * Real.sinh z.im := by
  have aux (a b : ℝ) :
      (cos (a + b * I)).re = Real.cos a * Real.cosh b ∧
      (sin (a + b * I)).im = Real.cos a * Real.sinh b := by
    simp [cos_add, sin_add, cos_mul_I, sin_mul_I, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_cosh, ← ofReal_sinh, mul_re, mul_im]
  simpa using aux z.re z.im

private lemma cos_lower {t : ℝ} (ht : |t| < 1) :
    0 < Real.cos 1 ∧ Real.cos 1 ≤ Real.cos t := by
  have hp := Real.pi_gt_three
  exact ⟨Real.cos_pos_of_mem_Ioo (by constructor <;> linarith),
    by simpa using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith : 1 ≤ π) ht.le⟩

private lemma kernel_bound {r d s : ℝ} {j : Fin 4} (hj : 3 ≠ j) (hr : 0 < r) (hd : |d| = r)
    (x : Space) (z : ℂ) (hz : |z.re| < 1)
    (hs : s ≤ r * Real.cos z.re * Real.exp (-|z.im|)) (q : Space) (hq : q ∈ ConeAt 3) :
    ‖kernel s r d j x z q‖ ≤ 1 := by
  have hqj : |q j| ≤ q 3 := by
    have h : q j ^ 2 ≤ q 3 ^ 2 := le_trans
      (Finset.single_le_sum (f := fun i => q i ^ 2) (fun i _ => sq_nonneg _)
        (by simp [hj.symm] : j ∈ Finset.univ.erase 3)) hq.2
    nlinarith [hq.1, sq_abs (q j)]
  have cp := (cos_lower hz).1.le.trans (cos_lower hz).2
  have e : Real.cosh z.im - |Real.sinh z.im| = Real.exp (-|z.im|) := by
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h), Real.cosh_sub_sinh]
    · rw [abs_of_nonpos h, neg_neg, abs_of_nonpos (by
        simpa [Real.sinh_neg] using Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr h)),
        sub_neg_eq_add, Real.cosh_add_sinh]
  rw [← e] at hs
  have h1 : -(d * (Real.cos z.re * Real.sinh z.im) * q j) ≤
      r * (Real.cos z.re * |Real.sinh z.im|) * q 3 := by
    apply (neg_le_abs _).trans
    rw [abs_mul, abs_mul, abs_mul, hd, abs_of_nonneg cp]
    exact mul_le_mul_of_nonneg_left hqj (by positivity)
  rw [kernel, norm_exp, Real.exp_le_one_iff]
  simp only [add_re, neg_re, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re,
    I_im, add_im, zero_mul, mul_zero, add_zero, zero_add, one_mul, zero_sub,
    (parts z).1, (parts z).2]
  linarith [mul_le_mul_of_nonneg_right hs hq.1]

private def box (H : ℝ) : Set ℂ := strip 0 ∩ {z | |z.im| < H}

private lemma box_open (H) : IsOpen (box H) :=
  (strip_open _).inter (isOpen_lt (by fun_prop) continuous_const)

private lemma box_convex (H) : Convex ℝ (box H) := by
  apply (strip_convex _).inter
  simpa [Metric.ball, Real.dist_eq, Set.preimage] using
    (convex_ball (0 : ℝ) H).linear_preimage imLm

lemma good_transform {x i r d} (h : Curve x 3 i r d) {f : ℝ → ℂ} {M : ℕ} (C : ℝ)
    (hf : ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ m : Measure Space, IsFiniteMeasure m ∧
      m (ConeAt 3)ᶜ = 0 ∧ m.real Set.univ ≤ C / s ^ M ∧
      ∀ t, s ≤ x t 3 → f t = ∫ q, weight 3 (x t 3 - s) (x t) q ∂m) : Good M f := by
  let a := min 1 (r * Real.cos 1)
  have ha : 0 < a := lt_min one_pos (mul_pos h.pos (cos_lower (by simp : |(0:ℝ)| < 1)).1)
  let B := C / a ^ M * Real.exp M
  have localPatch (z : ℂ) (hz : z ∈ strip 0) :
      ∃ U G, z ∈ U ∧ Patch f U G ∧ ‖G z‖ ≤ B * Real.exp (M * |z.im|) := by
    let H := |z.im| + 1
    have hH : 0 < H := by unfold H; positivity
    let s := a * Real.exp (-H)
    have hs : 0 < s := mul_pos ha (Real.exp_pos _)
    have hs1 : s ≤ 1 := mul_le_one₀ (min_le_left _ _) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith))
    have hl (u : ℂ) (hu : u ∈ box H) : s ≤ r * Real.cos u.re * Real.exp (-|u.im|) := by
      have hc := cos_lower (show |u.re| < 1 by simpa [strip] using hu.1)
      exact mul_le_mul ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hc.2 h.pos.le))
        (Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hu.2))) (Real.exp_pos _).le
        (mul_nonneg h.pos.le (hc.1.le.trans hc.2))
    obtain ⟨m, hm, cone, mass, val⟩ := hf s hs hs1
    let g := kernel s r d i (x 0)
    have hb : ∀ᵐ q ∂m, ∀ u ∈ box H, ‖g u q‖ ≤ 1 := by
      have hq : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr cone
      filter_upwards [hq] with q hq u hu
      exact kernel_bound h.ne h.pos h.size _ _ (by simpa [strip] using hu.1) (hl u hu) _ hq
    have hz' : z ∈ box H := ⟨hz, show |z.im| < H by unfold H; linarith⟩
    refine ⟨box H, fun u => ∫ q, g u q ∂m, hz', ⟨box_open _, box_convex _, ?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      exact ⟨by simpa [strip] using hu.1, by simpa using hH⟩
    · apply integral_diff m _ (box_open H) g _ _ hb
      · unfold g kernel Function.uncurry
        fun_prop
      · intro q
        unfold g kernel
        fun_prop
    · intro t ht
      have ht' : s ≤ x t 3 := by simpa [h.fst] using hl t ht
      rw [val t ht']
      exact integral_congr_ae (Eventually.of_forall (kernel_real h s t))
    · apply (norm_integral_le_of_norm_le_const (hb.mono fun q hq => hq z hz')).trans
      rw [one_mul]
      apply mass.trans_eq
      unfold s B H
      rw [mul_pow, ← Real.exp_nat_mul, div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp _),
        ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have val (t : ℝ) (ht : (t : ℂ) ∈ strip 0) : extend f t = f t := by
    obtain ⟨U, G, hu, hg, _⟩ := localPatch t ht
    exact (hg.agree hu).trans (hg.2.2.2.2 t hu)
  refine ⟨extend f, B, ⟨strip_open _, strip_convex _, fun z hz => by simpa [strip] using hz,
    ?_, val⟩, ?_⟩
  · intro z hz
    obtain ⟨U, G, hu, hg, _⟩ := localPatch z hz
    exact ((hg.2.2.2.1.differentiableAt (hg.1.mem_nhds hu)).congr_of_eventuallyEq
      (hg.agree.eventuallyEq_of_mem (hg.1.mem_nhds hu))).differentiableWithinAt
  · intro z hz
    obtain ⟨U, G, hu, hg, hb⟩ := localPatch z hz
    rwa [hg.agree hu]

end Arc
end
end TargetReconstruction.Rotation
