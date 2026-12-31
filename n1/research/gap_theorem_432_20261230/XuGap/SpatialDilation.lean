import XuGap.SpatialRange

/-!
# Diagonal dilation of a spatial transfer kernel

An arbitrary translation of the momentum box only modulates the
kernel. Its square integral depends on the three widths through the
determinant once, with the Euclidean coordinate measure.
-/

noncomputable section

open MeasureTheory Real Filter

open scoped InnerProductSpace SchwartzMap FourierTransform

namespace XuGap

def spatialDilation (b : Fin 3 → ℝ) : Spatial →ₗ[ℝ] Spatial :=
  Matrix.toEuclideanLin (Matrix.diagonal b)

theorem spatialDilation_apply (b : Fin 3 → ℝ) (x : Spatial) (i : Fin 3) :
    spatialDilation b x i = b i * x i :=
  Matrix.mulVec_diagonal b (WithLp.equiv 2 (Fin 3 → ℝ) x) i

theorem spatialDilation_det (b : Fin 3 → ℝ) :
    LinearMap.det (spatialDilation b) = b 0 * b 1 * b 2 := by
  rw [spatialDilation, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_diagonal, Fin.prod_univ_three]

theorem spatialDilation_pairing {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) (x k : Spatial) :
    ⟪spatialDilation b x, spatialDilation (fun i => (b i)⁻¹) k⟫_ℝ = ⟪x,k⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatialDilation_apply, spatialDilation_apply]
  change ⟪b i • x i, (b i)⁻¹ • k i⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp [(hb i).ne']

theorem spatialDilation_cont (b : Fin 3 → ℝ) : Continuous (spatialDilation b) :=
  (spatialDilation b).continuous_of_finiteDimensional

variable {b : Fin 3 → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem spatialDilation_integrable (hb : ∀ i, 0 < b i) {f : Spatial → F}
    (hf : Integrable f) (hc : Continuous f) :
    Integrable (fun x => f (spatialDilation b x)) := by
  have hd : LinearMap.det (spatialDilation b) ≠ 0 := by
    rw [spatialDilation_det]
    exact (mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)).ne'
  apply (integrable_map_measure hc.aestronglyMeasurable
    (spatialDilation_cont b).aemeasurable).mp
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem spatialDilation_integral (hb : ∀ i, 0 < b i) {f : Spatial → F} (hc : Continuous f) :
    (∫ x, f (spatialDilation b x)) = (b 0 * b 1 * b 2)⁻¹ • ∫ x, f x := by
  have hd : 0 < LinearMap.det (spatialDilation b) := by
    rw [spatialDilation_det]
    exact mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)
  rw [← integral_map (spatialDilation_cont b).aemeasurable hc.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hd), spatialDilation_det]

def spatialPhase (k x : Spatial) : ℂ := Complex.exp ((⟪x,k⟫_ℝ : ℂ) * Complex.I)

theorem spatialPhase_norm (k x : Spatial) : ‖spatialPhase k x‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]

theorem spatialPhase_cont (k : Spatial) : Continuous (spatialPhase k) :=
  ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
    continuous_const).cexp

def boxKernel (g : 𝓢(Spatial, ℂ)) (b : Fin 3 → ℝ) (p x : Spatial) :=
  (↑(b 0 * b 1 * b 2) : ℂ) * (g (spatialDilation b x) * spatialPhase (-p) x)

theorem boxKernel_cont (g : 𝓢(Spatial, ℂ)) (b : Fin 3 → ℝ) (p : Spatial) :
    Continuous (boxKernel g b p) :=
  continuous_const.mul ((g.continuous.comp (spatialDilation_cont b)).mul (spatialPhase_cont _))

theorem boxKernel_norm (g : 𝓢(Spatial, ℂ)) (hb : ∀ i, 0 < b i) (p x : Spatial) :
    ‖boxKernel g b p x‖ = b 0 * b 1 * b 2 * ‖g (spatialDilation b x)‖ := by
  rw [boxKernel, norm_mul, norm_mul, spatialPhase_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)).le]

theorem boxKernel_integrable (g : 𝓢(Spatial, ℂ)) (hb : ∀ i, 0 < b i) (p : Spatial) :
    Integrable (boxKernel g b p) ∧ Integrable (fun x => ‖boxKernel g b p x‖^2) := by
  have h := spatialDilation_integrable hb g.integrable g.continuous
  have h2 := spatialDilation_integrable hb
    ((g.memLp (↑(2 : ℕ))).integrable_norm_pow (by decide)) (g.continuous.norm.pow 2)
  constructor
  · apply (h.norm.const_mul (b 0 * b 1 * b 2)).mono' (boxKernel_cont _ _ _).aestronglyMeasurable
    exact Eventually.of_forall fun x => (boxKernel_norm g hb p x).le
  · simp_rw [boxKernel_norm g hb p, mul_pow]
    exact h2.const_mul _

theorem boxKernel_square (g : 𝓢(Spatial, ℂ)) (hb : ∀ i, 0 < b i) (p : Spatial) :
    (∫ x, ‖boxKernel g b p x‖^2) = b 0 * b 1 * b 2 * ∫ x, ‖g x‖^2 := by
  simp_rw [boxKernel_norm g hb p, mul_pow, integral_const_mul]
  rw [spatialDilation_integral hb (f := fun x => ‖g x‖^2) (g.continuous.norm.pow 2), smul_eq_mul]
  have hd := mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)
  field_simp

end XuGap
