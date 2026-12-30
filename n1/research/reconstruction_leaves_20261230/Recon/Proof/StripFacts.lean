import Recon.Stmt.Fixed
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Fourier.AddCircle

/-! # The node `StripFacts`: functions on the strip `0 ≤ Im t ≤ π`

(a) A function that is zero on the lower edge is zero: near the edge, the product of its four rotations about the centre of a square is zero
on the boundary of the square.
(b) A bounded function with the period `iπ` is constant: by Cauchy's theorem on rectangles its Fourier coefficients on vertical segments are those
of a constant.
Two strips that fit together are reduced to this by squares, sums and differences. -/

noncomputable section
open scoped Topology Real
open MeasureTheory Filter Complex Set

namespace Recon.Strip
open Recon.Fixed (cl op)

theorem op_cl : op ⊆ cl := fun _ h => ⟨h.1.le, h.2.le⟩
theorem op_open : IsOpen op := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
theorem op_convex : Convex ℝ op := (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt π)

/-! ## Zero on one edge -/

variable {g : ℂ → ℂ}

/-- The open square with half side `y` about `0`. -/
def sq (y : ℝ) : Set ℂ := Ioo (-y) y ×ℂ Ioo (-y) y

theorem sq_im {y : ℝ} {z : ℂ} (hz : z ∈ sq y) : |z.re| < y ∧ |z.im| < y := ⟨abs_lt.2 hz.1, abs_lt.2 hz.2⟩

theorem near (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (h0 : ∀ s : ℝ, g s = 0) {z : ℂ} (h : 0 < z.im) (h' : z.im ≤ π / 2) :
    g z = 0 := by
  have hy := neg_lt_self h
  have cs : closure (sq z.im) = Icc (-z.im) z.im ×ℂ Icc (-z.im) z.im := by rw [sq, closure_reProdIm, closure_Ioo hy.ne]
  have co (c : ℂ) (hr : ∀ w : ℂ, |w.re| ≤ z.im → |w.im| ≤ z.im → |(c * w).im| ≤ z.im)
      (hr' : ∀ w : ℂ, |w.re| < z.im → |w.im| < z.im → |(c * w).im| < z.im) : DiffContOnCl ℂ (fun w => g (z + c * w)) (sq z.im) := by
    refine ⟨hd.comp (by fun_prop) fun w hw => ?_, hc.comp (by fun_prop) fun w hw => ?_⟩
    · have := abs_lt.1 (hr' w (sq_im hw).1 (sq_im hw).2)
      exact ⟨by rw [add_im]; linarith, by rw [add_im]; linarith⟩
    · rw [cs] at hw
      have := abs_le.1 (hr w (abs_le.2 hw.1) (abs_le.2 hw.2))
      exact ⟨by rw [add_im]; linarith, by rw [add_im]; linarith⟩
  have edge (w : ℂ) (e : w.im = -z.im) : g (z + w) = 0 := by
    have : z + w = ((z + w).re : ℂ) := Complex.ext rfl (by simp [e])
    rw [this]; exact h0 _
  have bd : Bornology.IsBounded (sq z.im) := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have key := eqOn_of_eqOn_frontier (f := fun w => (g (z + 1 * w) * g (z + -1 * w)) * (g (z + I * w) * g (z + -I * w))) (g := fun _ => 0) bd
    (((co 1 (by simp) (by simp)).smul (co (-1) (by simp) (by simp))).smul
      ((co I (by simp +contextual) (by simp +contextual)).smul (co (-I) (by simp +contextual) (by simp +contextual)))) diffContOnCl_const
    (fun w hw => by
      dsimp only
      rw [sq, frontier_reProdIm, frontier_Ioo hy] at hw
      rcases hw with ⟨-, e | e⟩ | ⟨e | e, -⟩
      · rw [edge (1 * w) (by simpa using e)]; simp
      · have e : w.im = z.im := e
        rw [edge (-1 * w) (by simp [e])]; simp
      · have e : w.re = -z.im := e
        rw [edge (I * w) (by simp [e])]; simp
      · have e : w.re = z.im := e
        rw [edge (-I * w) (by simp [e])]; simp)
    (show (0 : ℂ) ∈ sq z.im from ⟨⟨by simpa using h, by simpa using h⟩, ⟨by simpa using h, by simpa using h⟩⟩)
  simpa using key

/-- Part (a) of the node. -/
theorem zero (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (h0 : ∀ s : ℝ, g s = 0) : ∀ t ∈ cl, g t = 0 := by
  have hp := Real.pi_pos
  have z0 : (((π / 4 : ℝ) : ℂ) * I) ∈ op := ⟨by simp; positivity, by simp; linarith⟩
  have h1 : EqOn g 0 op := (hd.analyticOnNhd op_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero op_convex.isPreconnected z0 (by
    have : op ∩ {z | z.im < π / 2} ∈ 𝓝 (((π / 4 : ℝ) : ℂ) * I) :=
      (op_open.inter (isOpen_lt continuous_im continuous_const)).mem_nhds ⟨z0, by simp; linarith⟩
    filter_upwards [this] with z hz using near hc hd h0 hz.1.1 hz.2.le)
  have dn : cl ⊆ closure op := fun t ht => by
    have : op = im ⁻¹' Ioo 0 π := rfl
    rw [this, closure_preimage_im, closure_Ioo hp.ne]; exact ht
  exact h1.of_subset_closure hc continuousOn_const op_cl dn

/-! ## One strip with a period -/

theorem mem (s : ℝ) {y : ℝ} (h : 0 ≤ y) (h' : y ≤ π) : (s + y * I : ℂ) ∈ cl := by simpa [cl] using ⟨h, h'⟩

theorem vert_cont (hc : ContinuousOn g cl) (s : ℝ) : ContinuousOn (fun y : ℝ => g (s + y * I)) (Icc 0 π) :=
  hc.comp (by fun_prop) fun y hy => by simpa [cl] using hy

/-- The integral over a vertical segment does not depend on the segment. -/
theorem vert (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (hp : ∀ s : ℝ, g (s + π * I) = g s) (s s' : ℝ) :
    ∫ y in (0 : ℝ)..π, g (s + y * I) = ∫ y in (0 : ℝ)..π, g (s' + y * I) := by
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g (⟨s, 0⟩ : ℂ) (⟨s', π⟩ : ℂ)
    (hc.mono fun z hz => by have := hz.2; rwa [uIcc_of_le Real.pi_pos.le] at this)
    (hd.mono fun z hz => by have := hz.2; rwa [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at this)
  simp only [ofReal_zero, zero_mul, add_zero, hp, sub_self, zero_add, smul_eq_mul] at h
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.1 h)).symm

theorem coeff_zero (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (hp : ∀ s : ℝ, g (s + π * I) = g s) {C : ℝ} (hb : ∀ t ∈ cl, ‖g t‖ ≤ C)
    {n : ℤ} (hn : n ≠ 0) (s : ℝ) : ∫ y in (0 : ℝ)..π, g (s + y * I) * cexp (-(2 * n * (s + y * I))) = 0 := by
  have per (s : ℝ) : g (s + π * I) * cexp (-(2 * n * (s + π * I))) = g s * cexp (-(2 * n * s)) := by
    rw [hp, show -(2 * n * (s + π * I)) = -(2 * n * s) + ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have c (s' : ℝ) := vert (g := fun z => g z * cexp (-(2 * n * z))) (hc.mul (by fun_prop)) (hd.mul (by fun_prop)) per s s'
  have bound (x : ℝ) (hx : 0 < x) : ‖∫ y in (0 : ℝ)..π, g (s + y * I) * cexp (-(2 * n * (s + y * I)))‖ ≤ C * π * x := by
    have n0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    rw [c (-Real.log x / (2 * n))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * x) fun y hy => ?_).trans (by
      rw [sub_zero, abs_of_pos Real.pi_pos]; exact le_of_eq (by ring))
    rw [uIoc_of_le Real.pi_pos.le] at hy
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul (hb _ (mem _ hy.1.le hy.2)) (le_of_eq ((congrArg Real.exp ?_).trans (Real.exp_log hx))) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hb 0 (by simp [cl, Real.pi_pos.le])))
    have : (2 * n * (((-Real.log x / (2 * n) : ℝ) : ℂ) + y * I)) = ((-Real.log x : ℝ) : ℂ) + ((2 * n * y : ℝ) : ℂ) * I := by
      have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      push_cast; field_simp; ring
    rw [this, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
  have t : Tendsto (fun x : ℝ => C * π * x) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => C * π * x := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto t (eventually_mem_nhdsWithin.mono bound))

theorem const (hc : ContinuousOn g cl) (hd : DifferentiableOn ℂ g op) (hp : ∀ s : ℝ, g (s + π * I) = g s) {C : ℝ} (hb : ∀ t ∈ cl, ‖g t‖ ≤ C) (s : ℝ) :
    g s = g 0 := by
  haveI : Fact (0 < π) := ⟨Real.pi_pos⟩
  have val (s : ℝ) : g s = (1 / π : ℝ) • ∫ y in (0 : ℝ)..π, g (s + y * I) := by
    let f : ℝ → ℂ := fun y => g (s + y * I)
    let F : C(AddCircle π, ℂ) := ⟨AddCircle.liftIco π 0 f, AddCircle.liftIco_zero_continuous (by simp [f, hp]) (vert_cont hc s)⟩
    have co (n : ℤ) : fourierCoeff F n = (1 / π : ℝ) • ∫ y in (0 : ℝ)..π, cexp (2 * π * I * (-n : ℤ) * y / π) • f y := by
      change fourierCoeff (AddCircle.liftIco π 0 f) n = _
      rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
      congr 1
      simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      dsimp only
      rw [AddCircle.liftIco_zero_coe_apply (Ioo_subset_Ico_self hx), fourier_coe_apply]
    have pi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have cz (n : ℤ) (hn : n ≠ 0) : fourierCoeff F n = 0 := by
      have e : ∫ y in (0 : ℝ)..π, cexp (2 * π * I * (-n : ℤ) * y / π) • f y =
          cexp (2 * n * s) * ∫ y in (0 : ℝ)..π, g (s + y * I) * cexp (-(2 * n * (s + y * I))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        dsimp only [f]
        rw [mul_left_comm, ← Complex.exp_add, smul_eq_mul, mul_comm]
        congr 2
        push_cast; field_simp; ring
      rw [co, e, coeff_zero hc hd hp hb hn s, mul_zero, smul_zero]
    have sm : Summable (fourierCoeff F) := summable_of_ne_finset_zero (s := {0}) fun n hn => cz n (by simpa using hn)
    have h := (has_pointwise_sum_fourier_series_of_summable sm ((0 : ℝ) : AddCircle π)).unique
      (hasSum_single 0 fun n hn => by rw [cz n hn, zero_smul])
    have F0 : F ((0 : ℝ) : AddCircle π) = g s := by
      change AddCircle.liftIco π 0 f _ = _
      rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Real.pi_pos⟩]; simp [f]
    rw [F0, co, fourier_zero, smul_eq_mul, mul_one] at h
    simpa [f] using h
  rw [val s, vert hc hd hp s 0, ← val 0, ofReal_zero]

/-- A continuous function on the line whose square is constant is constant. -/
theorem root {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ s, f s ^ 2 = f 0 ^ 2) (s : ℝ) : f s = f 0 := by
  by_cases z : f 0 = 0
  · have := h s
    rw [z] at this ⊢
    simpa using this
  · rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn (continuousOn_const (c := f 0)) (fun s _ => h s) (fun _ => z) with e | e
    · exact e (mem_univ s)
    · exact absurd ((self_eq_neg ℂ ℂ).1 (e (mem_univ 0))) z

end Recon.Strip

namespace Recon.Fixed
open Strip

theorem line {g : ℂ → ℂ} (hc : ContinuousOn g cl) : Continuous fun s : ℝ => g s :=
  hc.comp_continuous continuous_ofReal fun s => ⟨by simp, by simp [Real.pi_pos.le]⟩

/-- **The node `StripFacts`.** -/
theorem stripFacts : StripFacts := by
  refine ⟨fun g hc hd h0 => zero hc hd h0, fun g g' a b hc hc' hd hd' ⟨C, hb⟩ a2 b2 h1 h2 => ?_⟩
  have e1 (s : ℝ) : g (s + π * I) ^ 2 = g' s ^ 2 := by rw [h1, mul_pow, a2, one_mul]
  have e2 (s : ℝ) : g' (s + π * I) ^ 2 = g s ^ 2 := by rw [h2, mul_pow, b2, one_mul]
  have n1 (t) (ht : t ∈ cl) : ‖g t ^ 2‖ ≤ C ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht).1 2
  have n2 (t) (ht : t ∈ cl) : ‖g' t ^ 2‖ ≤ C ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht).2 2
  have p := const (g := fun t => g t ^ 2 + g' t ^ 2) ((hc.pow 2).add (hc'.pow 2)) ((hd.pow 2).add (hd'.pow 2))
    (fun s => by dsimp only; rw [e1, e2, add_comm]) (fun t ht => (norm_add_le _ _).trans (add_le_add (n1 t ht) (n2 t ht)))
  have m := const (g := fun t => (g t ^ 2 - g' t ^ 2) ^ 2) (((hc.pow 2).sub (hc'.pow 2)).pow 2) (((hd.pow 2).sub (hd'.pow 2)).pow 2)
    (fun s => by dsimp only; rw [e1, e2]; ring)
    (fun t ht => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (n1 t ht) (n2 t ht))) 2)
  have m' := root (f := fun s : ℝ => g s ^ 2 - g' s ^ 2) (((line hc).pow 2).sub ((line hc').pow 2)) fun s => by simpa using m s
  have r := root (f := fun s : ℝ => g s) (line hc) fun s => by
    have x := p s
    have y := m' s
    simp only [ofReal_zero] at x y ⊢
    linear_combination (x + y) / 2
  intro s
  simpa using r s

example : StripFacts := stripFacts

end Recon.Fixed
