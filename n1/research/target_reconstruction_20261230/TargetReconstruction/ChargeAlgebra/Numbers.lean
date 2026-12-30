import TargetReconstruction.ChargeAlgebra.Limits

namespace TargetReconstruction.ChargeAlgebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- Spatial rescaling multiplies the integral by the cube of the radius. -/
theorem integral_scale {h : ℕ → Test} (hs : IsChargeSequence h) (r : ℕ) :
    (∫ x, h r x) = (((r : ℝ) + 1)^3 : ℝ) • (∫ x, h 0 x) := by
  obtain ⟨t,b,_,_,_,_,hb⟩ := hs
  let d : Fin 4 → ℝ := fun i => if i = 3 then 1 else ((r : ℝ) + 1)⁻¹
  let L : Space →ₗ[ℝ] Space := Matrix.toLpLin 2 2 (Matrix.diagonal d)
  have hdet : LinearMap.det L = (((r : ℝ) + 1)^3)⁻¹ := by
    simp [L, LinearMap.det_toLpLin, Matrix.det_diagonal, Fin.prod_univ_four, d, mul_assoc,
      pow_succ]
  have hn : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
  have hcomp (x : Space) : h r x = h 0 (L x) := by
    have hL (i : Fin 4) : L x i = d i * x i := Matrix.mulVec_diagonal d x.ofLp i
    have hi (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    simp [hb, hL, d, hi, div_eq_mul_inv, mul_comm]
  simp_rw [hcomp]
  rw [← integral_map L.continuous_of_finiteDimensional.measurable.aemeasurable
    (h 0).continuous.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hdet, inv_inv, abs_of_nonneg (by positivity)]

/-- Averages of cubed radii eventually exceed every real bound. -/
theorem cubes_grow {m : ℕ → ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ R r, 0 ≤ w R r)
    (hs : ∀ R, ∑ r ∈ Finset.range (m R), w R r = 1)
    (ht : ∀ r, Tendsto (fun R => w R r) atTop (𝓝 0)) (c : ℝ) :
    ∀ᶠ R in atTop, c < ∑ r ∈ Finset.range (m R), w R r * ((r : ℝ) + 1)^3 := by
  have h : ∀ᶠ r : ℕ in atTop, -((r : ℝ) + 1)^3 ≤ -(c + 1) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with r hr
    apply neg_le_neg
    exact (add_le_add_left hr 1).trans (le_self_pow₀ (by simp) (by decide))
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_lt_neg_iff] using
    average_lt hw hs ht _ (show -(c + 1) < -c by linarith) h

/-- If the scalar contribution converges along a ball average, it vanishes identically there. -/
theorem number_zero {h : ℕ → Test} (hh : IsBallAverage h) {e z : ℂ}
    (hz : Tendsto (fun R => e * ∫ x, h R x) atTop (𝓝 z)) (R : ℕ) :
    e * (∫ x, h R x) = 0 := by
  obtain ⟨h₀,hseq,m,w,hw,hs,ht,he⟩ := hh
  let a := e * ∫ x, h₀ 0 x
  let u (n : ℕ) := ∑ r ∈ Finset.range (m n), w n r * ((r : ℝ) + 1)^3
  have fac (n : ℕ) : e * (∫ x, h n x) = (u n : ℂ) * a := by
    change e * SchwartzMap.integralCLM ℂ volume (h n) = _
    simp only [he, map_sum, map_smul, SchwartzMap.integralCLM_apply,
      smul_eq_mul, u, ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_scale hseq, Complex.real_smul]
    dsimp [a]
    ring
  rw [fac]
  suffices a = 0 by rw [this, mul_zero]
  by_contra ha
  have hu : Tendsto u atTop (𝓝 (z / a).re) := by
    have hlim := (Complex.continuous_re.tendsto (z / a)).comp (hz.div_const a)
    simpa only [Function.comp_def, fac, mul_div_cancel_right₀ _ ha, ofReal_re] using hlim
  obtain ⟨n,hn,hn'⟩ := ((hu.eventually_lt_const (lt_add_one _)).and
    (cubes_grow hw hs ht ((z / a).re + 1))).exists
  exact (not_lt_of_ge hn.le) hn'

end
end TargetReconstruction.ChargeAlgebra

