import ChargeLimit.TimeWall
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The normalization of a test is invariant under the spin action,
including the boosts used to reconstruct all four components. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Physical.Frames

lemma metric_sq : diagonal metric * diagonal metric = 1 := by
  rw [diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  simp only [metric]
  split <;> norm_num

lemma metric_inverse (A : Spin) :
    lorentz A⁻¹ = diagonal metric * (lorentz A)ᵀ * diagonal metric := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,← signs]
  ring

theorem abs_det (A : Spin) : |(lorentz A).det| = 1 := by
  have h := congrArg Matrix.det (matrices A)
  rw [metric_inverse,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,Matrix.det_one] at h
  have hm := congrArg Matrix.det metric_sq
  rw [Matrix.det_mul,Matrix.det_one] at hm
  have he : (lorentz A).det ^ 2 = 1 := calc
    _ = (diagonal metric).det * (diagonal metric).det * (lorentz A).det ^ 2 := by
      rw [hm,one_mul]
    _ = _ := by rw [← h]; ring
  rcases sq_eq_one_iff.mp he with he|he <;> simp [he]

theorem lorentz_volume (A : Spin) : MeasurePreserving (L A) volume volume := by
  let f : X →ₗ[ℝ] X := Matrix.toEuclideanLin (lorentz A)
  have h : |LinearMap.det f| = 1 := by
    change |LinearMap.det (Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 4))
      (PiLp.basisFun 2 ℝ (Fin 4)) (lorentz A))| = 1
    rw [LinearMap.det_toLin,abs_det]
  have hn : LinearMap.det f ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨(L A).continuous.measurable,?_⟩
  change Measure.map f volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,h,
    inv_one,ENNReal.ofReal_one,one_smul]

theorem tilt_integral (A : Spin) (f : Test) : (∫ x, tilt 0 A f x) = ∫ x, f x := by
  simp only [tilt_eval,event,zero_add]
  exact (lorentz_volume A).integral_comp (L A).toHomeomorph.toMeasurableEquiv.measurableEmbedding f

end ChargeLimit.Physical.Frames
