import TargetReconstruction.Rotation.Rate

/-! # Periodic continuation and the Fourier cutoff -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate Real
noncomputable section
namespace Arc


def Patch (f : ℝ → ℂ) (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  IsOpen U ∧ Convex ℝ U ∧ (∀ z ∈ U, (z.re : ℂ) ∈ U) ∧
    DifferentiableOn ℂ F U ∧ ∀ t : ℝ, (t : ℂ) ∈ U → F t = f t

def extend (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (Classical.epsilon fun F => ∃ U, z ∈ U ∧ Patch f U F) z

lemma Patch.agree {f U F} (h : Patch f U F) : Set.EqOn (extend f) F U := by
  intro z hz
  let G := Classical.epsilon fun G => ∃ V, z ∈ V ∧ Patch f V G
  obtain ⟨V, hv, g⟩ : ∃ V, z ∈ V ∧ Patch f V G :=
    Classical.epsilon_spec (p := fun G => ∃ V, z ∈ V ∧ Patch f V G) ⟨F, U, hz, h⟩
  have ho := g.1.inter h.1
  have hr : (z.re : ℂ) ∈ V ∩ U := ⟨g.2.2.1 z hv, h.2.2.1 z hz⟩
  have ht : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun x hx => fun he => hx (ofReal_injective he))
  apply (g.2.2.2.1.analyticOnNhd g.1 |>.mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    ((h.2.2.2.1.analyticOnNhd h.1).mono Set.inter_subset_right)
    (g.2.1.inter h.2.1).isPreconnected hr _ (show z ∈ V ∩ U from ⟨hv, hz⟩)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hr))] with x hx
  exact (g.2.2.2.2 x hx.1).trans (h.2.2.2.2 x hx.2).symm

def strip (a : ℝ) := {z : ℂ | |z.re - a| < 1}

lemma strip_open (a) : IsOpen (strip a) :=
  isOpen_lt (by fun_prop) continuous_const

lemma strip_convex (a) : Convex ℝ (strip a) := by
  simpa [strip, Metric.ball, Real.dist_eq, Set.preimage] using
    (convex_ball a (1 : ℝ)).linear_preimage reLm

private lemma cover (x : ℝ) :
    ∃ (m : ℤ) (k : Fin 4), |x - m * (2 * π) - k * (π / 2)| < 1 := by
  obtain ⟨m, ⟨h₁, h₂⟩, _⟩ :=
    existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) x (-π / 4)
  rw [zsmul_eq_mul] at h₁ h₂
  have hp := Real.pi_lt_four
  refine ⟨m, ?_⟩
  by_cases a : x - m * (2 * π) < π / 4
  · exact ⟨0, by norm_num; rw [abs_lt]; constructor <;> linarith⟩
  by_cases b : x - m * (2 * π) < 3 * π / 4
  · exact ⟨1, by norm_num; rw [abs_lt]; constructor <;> linarith⟩
  by_cases c : x - m * (2 * π) < 5 * π / 4
  · exact ⟨2, by norm_num; rw [abs_lt]; constructor <;> linarith⟩
  exact ⟨3, by norm_num; rw [abs_lt]; constructor <;> linarith⟩

private lemma horizontal (H : ℂ → ℂ) (hd : Differentiable ℂ H)
    (hp : Function.Periodic H ((2 * π : ℝ) : ℂ)) (y : ℝ) :
    (∫ x : ℝ in 0..2*π, H x) = ∫ x : ℝ in 0..2*π, H (x + y * I) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn H 0
    (⟨2*π, y⟩ : ℂ) hd.differentiableOn
  have e (t : ℝ) : H (((2*π : ℝ) : ℂ) + t * I) = H (t * I) :=
    (congrArg H (add_comm _ _)).trans (hp _)
  change (_ - _ + I • (∫ t : ℝ in (0:ℂ).im..y, H (((2*π : ℝ) : ℂ) + t * I))) - _ = 0 at h
  simpa only [e, zero_re, zero_im, ofReal_zero, zero_mul, add_zero, zero_add,
    add_sub_cancel_right, sub_eq_zero] using h

private lemma cutoff (F : ℂ → ℂ) (hd : Differentiable ℂ F)
    (hp : Function.Periodic F ((2 * π : ℝ) : ℂ))
    (M : ℕ) (C : ℝ) (hb : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (M * |z.im|))
    (n : ℤ) (hn : n ∉ Finset.Icc (-(M : ℤ)) M) :
    (∫ x : ℝ in 0..2*π, cexp (I * (-n : ℂ) * x) * F x) = 0 := by
  let H := fun z : ℂ => cexp (I * (-n : ℂ) * z) * F z
  have hH : Differentiable ℂ H := by unfold H; fun_prop
  have per : Function.Periodic H ((2 * π : ℝ) : ℂ) := by
    intro z
    unfold H
    rw [hp z, mul_add, exp_add, show I * (-n : ℂ) * ((2 * π : ℝ) : ℂ) =
      ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]
  have bound (y : ℝ) : ‖∫ x : ℝ in 0..2*π, H x‖ ≤
      C * Real.exp (M * |y| + n * y) * |2 * π - 0| := by
    rw [horizontal H hH per y]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    unfold H
    rw [norm_mul, norm_exp, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc]
    have e : (I * (-n : ℂ) * (x + y * I)).re = n * y := by simp [mul_re, mul_im]
    rw [e]
    have b := hb (x + y * I)
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at b
    nlinarith [mul_le_mul_of_nonneg_left b (Real.exp_pos ((n : ℝ) * y)).le]
  suffices h : ∃ a : ℝ, a < 0 ∧ ∀ t : ℝ, 0 ≤ t →
      ‖∫ x : ℝ in 0..2*π, H x‖ ≤ C * Real.exp (a * t) * |2 * π - 0| by
    obtain ⟨a, ha, h⟩ := h
    have hl := ((Real.tendsto_exp_atBot.comp
      (tendsto_const_mul_atBot_of_neg ha |>.mpr tendsto_id)).const_mul C).mul_const |2 * π - 0|
    apply norm_le_zero_iff.mp
    simpa [H] using le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (eventually_ge_atTop (0 : ℝ) |>.mono h)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · refine ⟨M + (n : ℝ), by exact_mod_cast (by omega : (M : ℤ) + n < 0), fun t ht => ?_⟩
    simpa [abs_of_nonneg ht, add_mul] using bound t
  · refine ⟨M - (n : ℝ), by exact_mod_cast (by omega : (M : ℤ) - n < 0), fun t ht => ?_⟩
    simpa [abs_of_nonneg ht, add_mul, sub_eq_add_neg] using bound (-t)

private lemma fourier_value (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = cexp (I * n * x) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private lemma finite (F : ℂ → ℂ) (hd : Differentiable ℂ F)
    (hp : Function.Periodic F ((2 * π : ℝ) : ℂ))
    (M : ℕ) (C : ℝ) (hb : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (M * |z.im|)) :
    Trigonometric M fun x => F x := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have p : Function.Periodic (fun t : ℝ => F t) (2 * π) := fun x => by
    simp only [ofReal_add, hp _]
  let g : C(AddCircle (2*π), ℂ) := ⟨p.lift, continuous_coinduced_dom.mpr
    (hd.continuous.comp continuous_ofReal)⟩
  have eg (x : ℝ) : g x = F x := rfl
  have zero (n : ℤ) (hn : n ∉ Finset.Icc (-(M : ℤ)) M) : fourierCoeff g n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral g n 0]
    simp only [zero_add, fourier_value, eg, smul_eq_mul, Int.cast_neg, cutoff F hd hp M C hb n hn,
      smul_zero]
  refine ⟨fourierCoeff g, fun x => ?_⟩
  have hs := has_pointwise_sum_fourier_series_of_summable (f := g)
    (summable_of_ne_finset_zero zero) x
  simp only [eg, fourier_value, smul_eq_mul] at hs
  exact hs.unique (hasSum_sum_of_ne_finset_zero (fun i hi => by rw [zero i hi, zero_mul]))

theorem finiteArcs : CircleFinite := by
  intro f M hp h
  choose F C hd he hb using h
  obtain ⟨k₀, _, hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  have localPatch (z : ℂ) : ∃ U G, z ∈ U ∧ Patch f U G ∧
      ‖G z‖ ≤ C k₀ * Real.exp (M * |z.im|) := by
    obtain ⟨m, k, hm⟩ := cover z.re
    let b := (m : ℝ) * (2 * π)
    let a := (k : ℝ) * (π / 2)
    have sub (w : ℂ) : w ∈ strip (a + b) ↔ |(w - b).re - a| < 1 := by
      simp only [strip, Set.mem_setOf_eq, sub_re, ofReal_re]
      rw [show w.re - (a + b) = w.re - b - a by ring]
    have hz : z ∈ strip (a + b) := (sub z).mpr (by simpa [b, a] using hm)
    refine ⟨strip (a+b), fun w => F k (w - b), hz, ⟨strip_open _, strip_convex _,
      fun w hw => by simpa [strip] using hw, ?_, ?_⟩, ?_⟩
    · exact (hd k).comp (by fun_prop : DifferentiableOn ℂ (fun w : ℂ => w - b) _)
        (fun w hw => (sub w).mp hw)
    · intro t ht
      change F k ((t : ℂ) - b) = _
      rw [← ofReal_sub, he k _ (by simpa [a] using (sub t).mp ht)]
      have p : Function.Periodic f (2 * π) := hp
      simpa [b, zsmul_eq_mul] using (p.zsmul m).sub_eq t
    · apply (hb k _ ((sub z).mp hz)).trans
      simp only [sub_im, ofReal_im, sub_zero]
      exact mul_le_mul_of_nonneg_right (hmax k (Finset.mem_univ k)) (by positivity)
  have diff : Differentiable ℂ (extend f) := by
    intro z
    obtain ⟨U, G, hz, hG, _⟩ := localPatch z
    exact (hG.2.2.2.1.differentiableAt (hG.1.mem_nhds hz)).congr_of_eventuallyEq
      (hG.agree.eventuallyEq_of_mem (hG.1.mem_nhds hz))
  have val (t : ℝ) : extend f t = f t := by
    obtain ⟨U, G, hz, hG, _⟩ := localPatch t
    exact (hG.agree hz).trans (hG.2.2.2.2 t hz)
  have per : Function.Periodic (extend f) ((2 * π : ℝ) : ℂ) := by
    have p : Patch f Set.univ (fun w => extend f (w + ((2*π : ℝ) : ℂ))) :=
      ⟨isOpen_univ, convex_univ, by simp, by fun_prop, fun t _ => by dsimp only; rw [← ofReal_add, val, hp]⟩
    exact fun z => (p.agree (Set.mem_univ z)).symm
  have b (z : ℂ) : ‖extend f z‖ ≤ C k₀ * Real.exp (M * |z.im|) := by
    obtain ⟨U, G, hz, hG, hB⟩ := localPatch z
    rwa [hG.agree hz]
  simpa only [val] using finite _ diff per M _ b

end Arc
end
end TargetReconstruction.Rotation
