import GoT.Compat
import GoT.Defs

/-! # Shrinking densities -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- averages of a continuous function against shrinking densities -/
theorem shrink_lim {e : ℕ → Test} (he : ShrinksTo 0 e) {F : E4 → ℂ} (hF : Continuous F) :
    Tendsto (fun j => ∫ x, e j x * F x) atTop (𝓝 (F 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt r0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨pos, one, supp⟩ := he n
  have re : ∀ y, e n y = ((e n y).re : ℂ) := fun y => Complex.ext rfl (by simp [(pos y).2])
  have nrm : ∀ y, ‖e n y‖ = (e n y).re := fun y => by
    rw [re y, Complex.norm_real, Real.norm_of_nonneg (pos y).1, Complex.ofReal_re]
  have ie : MeasureTheory.Integrable (e n) := (e n).integrable
  have near : ∀ x, ‖e n x * (F x - F 0)‖ ≤ (e n x).re * (ε / 2) := by
    intro x
    by_cases hx : x ∈ tsupport (e n)
    · have a := supp hx
      have b : dist x 0 < r := (Metric.mem_closedBall.mp a).trans_lt
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)
      have c := hr b
      rw [norm_mul, nrm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left c.le (pos x).1
    · have z : e n x = 0 := image_eq_zero_of_nmem_tsupport hx
      simp [z]
  have ii : MeasureTheory.Integrable (fun x => e n x * (F x - F 0)) := by
    refine (ie.re.mul_const (ε / 2)).mono' ?_ (Eventually.of_forall near)
    exact ((e n).continuous.mul (hF.sub continuous_const)).aestronglyMeasurable
  have i0 : MeasureTheory.Integrable (fun x => e n x * F 0) := ie.mul_const _
  have dif : (∫ x, e n x * F x) - F 0 = ∫ x, e n x * (F x - F 0) := by
    have : (fun x => e n x * F x) = fun x => e n x * (F x - F 0) + e n x * F 0 := by
      funext x; ring
    rw [this, MeasureTheory.integral_add ii i0, MeasureTheory.integral_mul_const, one]; ring
  rw [dist_eq_norm, dif]
  refine (MeasureTheory.norm_integral_le_of_norm_le (ie.re.mul_const _)
    (Eventually.of_forall near)).trans_lt ?_
  have : ∫ x, (e n x).re = 1 := by
    have := integral_re ie
    simpa [one] using this
  change ∫ x, (e n x).re * (ε / 2) < ε
  rw [MeasureTheory.integral_mul_const, this]; linarith

/-- Shrinking densities exist at every point. -/
theorem exists_shrinks (x : E4) : ∃ e : ℕ → Test, ShrinksTo x e := by
  have key (n : ℕ) : ∃ f : Test, (∀ y, 0 ≤ (f y).re ∧ (f y).im = 0) ∧ ∫ y, f y = 1 ∧
      tsupport f ⊆ Metric.closedBall x (1 / (n + 1)) := by
    let b : ContDiffBump x := ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
      apply one_div_lt_one_div_of_lt <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
    let g : E4 → ℂ := fun y => ((b.normed MeasureTheory.volume y : ℝ) : ℂ)
    have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
    have ts : tsupport g ⊆ Metric.closedBall x (1 / (n + 1)) := by
      rw [← b.tsupport_normed_eq (μ := MeasureTheory.volume)]
      exact closure_mono fun y hy h => hy (by simp [g, h])
    have gc : HasCompactSupport g :=
      (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) ts
    refine ⟨gc.toSchwartzMap gs, fun y => ⟨?_, ?_⟩, ?_, ts⟩
    · exact b.nonneg_normed y
    · rfl
    · change ∫ y, ((b.normed MeasureTheory.volume y : ℝ) : ℂ) = 1
      rw [integral_complex_ofReal, b.integral_normed]; rfl
  choose f hf using key
  exact ⟨f, hf⟩

theorem integral_der (h h' : Test) (e : E4) (q : ∀ x, h' x = fderiv ℝ h x e) : ∫ x, h' x = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := MeasureTheory.volume) (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun _ : E4 => (1 : ℂ))
    (f' := fun _ => 0) (g := h) (g' := h') (v := e) (by simp) (by simpa using h'.integrable)
    (by simpa using h.integrable) (fun x => by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) x).hasLineDerivAt e)
    (fun x => by rw [q]; exact h.differentiableAt.hasFDerivAt.hasLineDerivAt e)
  simpa using this

end GoT
