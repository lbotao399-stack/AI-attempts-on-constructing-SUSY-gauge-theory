import GoldBare

/-! # A retained scalar representation for a pair of physical strengths

The representing scalar can vary with depth. Its second moment in the
retained vacuum is controlled by the original two-bilinear expectation.
There is no condition on the zeros of the vacuum density.
-/
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

namespace ChiralBound

theorem cancel {z y b : ℂ} (h : ChiralBound z y b) : z * (y/z) = y := by
  by_cases hz : z = 0
  · have he := h.2.2
    rw [hz,norm_zero,zero_mul] at he
    have hy : y = 0 := by
      by_contra hy
      exact (not_lt.mpr he) (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hy) 2))
    simp [hy]
  exact mul_div_cancel₀ _ hz

theorem quotient_cost {z y b : ℂ} (h : ChiralBound z y b) :
    4 * (‖z‖ * ‖y/z‖^2) ≤ ‖b‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [mul_left_comm,norm_div,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  exact (mul_le_mul_of_nonneg_left h.2.2 (norm_nonneg _)).trans_eq (by ring)

theorem integrated_cost {X : Type} [MeasurableSpace X] {μ : Measure X} {z y b : X → ℂ}
    (h : ∀ᵐ s ∂μ, ChiralBound (z s) (y s) (b s))
    (hz : Integrable z μ) (hy : Integrable y μ) (hb : Integrable b μ) :
    Integrable (fun s => ‖z s‖ * ‖y s / z s‖^2) μ ∧
    4 * (∫ s, ‖z s‖ * ‖y s / z s‖^2 ∂μ) ≤ ‖∫ s, b s ∂μ‖ := by
  have hm : AEStronglyMeasurable (fun s => ‖z s‖ * ‖y s / z s‖^2) μ :=
    (hz.norm.aestronglyMeasurable.aemeasurable.mul
      ((hy.aestronglyMeasurable.aemeasurable.div hz.aestronglyMeasurable.aemeasurable).norm.pow_const
        2)).aestronglyMeasurable
  have hi : Integrable (fun s => ‖z s‖ * ‖y s / z s‖^2) μ := by
    apply (hb.norm.div_const 4).mono' hm
    filter_upwards [h] with s hs
    rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    exact hs.quotient_cost
  refine ⟨hi,?_⟩
  have he : (∫ s, b s ∂μ) = ((∫ s, ‖b s‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (h.mono fun _ hs => Complex.eq_coe_norm_of_nonneg hs.2.1)
  rw [he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ← integral_const_mul]
  exact integral_mono_ae (hi.const_mul 4) hb.norm (h.mono fun _ hs => hs.quotient_cost)

end ChiralBound

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

theorem retainedBeam_quotient {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+d)) b w)
    (x y : Site (cell m B R.L (i+d))) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4)
    (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i d b w (fun _ => 1)) :
    let O := fun U => latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ)
    let A := fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
      latticeField y U (.bilinear (decide (γ.val < 2)))
    let f := fun s => retainedBeam G m B β i d b w O s / z s
    let v := ∫ s, z s ∂city _
    v ≠ 0 ∧ Integrable (fun s => z s * f s) (city _) ∧
      (∫ s, z s * f s ∂city _) / v = expectation b w O ∧
      Integrable (fun s => ‖z s‖ * ‖f s‖^2) (city _) ∧
      4 * (∫ s, ‖z s‖ * ‖f s‖^2 ∂city _) / ‖v‖ ≤ ‖expectation b w A‖ := by
  intro O A f v
  have ho : Tame O := (Reflection.latticeField_tame _ _).mul (Reflection.latticeField_tame _ _)
  have ha : Tame A := (Reflection.latticeField_tame _ _).mul (Reflection.latticeField_tame _ _)
  let F := retainedBeam G m B β i d b w O
  let H := retainedBeam G m B β i d b w A
  have hb : ∀ᵐ s ∂city _, ChiralBound (z s) (F s) (H s) := by
    filter_upwards [hz] with s hs
    rw [hs]
    exact retainedBeam_chiral G m B β i d h x y hd ρ σ α τ υ γ s
  have hF : Integrable F (city _) := (retainedBeam_total G m B β i d h ho).1
  have hH : Integrable H (city _) := (retainedBeam_total G m B β i d h ha).1
  have hZ := (retainedBeam_total G m B β i d h (tame_const 1)).1.congr hz.symm
  obtain ⟨hi,hI⟩ := ChiralBound.integrated_cost hb hZ hF hH
  have he : (fun s => z s * f s) =ᵐ[city _] F := hb.mono fun _ hs => hs.cancel
  have hv : v = ∫ s, retainedBeam G m B β i d b w (fun _ => 1) s ∂city _ := integral_congr_ae hz
  obtain ⟨hn,hy⟩ := retainedBeam_expectation G m B β i d h ho
  refine ⟨ne_of_eq_of_ne hv hn,hF.congr he.symm,?_,hi,?_⟩
  · rw [integral_congr_ae he,hv]
    exact hy
  · rw [← (retainedBeam_expectation G m B β i d h ha).2,norm_div,hv]
    exact div_le_div_of_nonneg_right hI (norm_nonneg _)
end
end Paper.Occupied
