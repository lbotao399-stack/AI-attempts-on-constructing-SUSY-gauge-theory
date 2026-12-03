import D10Path
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Determinant

/-! Entrywise-continuous finite Hermitian matrices. -/
namespace D10Review

/-- Actual square complex matrices with continuous entries and unequal variational negative
indices attain determinant zero over a preconnected parameter space. -/
theorem det_zero_of_matrix_inertia_ne {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Fintype ι] [DecidableEq ι] (A : X → Matrix ι ι ℂ)
    (hA : ∀ i j, Continuous fun t => A t i j) (hH : ∀ t, (A t).IsHermitian) (a b : X)
    (hneq : inertia (A a).toEuclideanLin ≠ inertia (A b).toEuclideanLin) :
    ∃ t, (A t).det = 0 := by
  let E := EuclideanSpace ℂ ι
  let e : Matrix ι ι ℂ ≃ₗ[ℂ] E →L[ℂ] E := Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hcontA : Continuous A := continuous_pi fun i => continuous_pi fun j => hA i j
  have hcont : Continuous (fun t => e (A t)) := e.toLinearMap.continuous_of_finiteDimensional.comp hcontA
  have hsym (t : X) : (e (A t)).toLinearMap.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH t)
  obtain ⟨t,v,hv,hzero⟩ := zero_mode_of_inertia_ne (fun t => e (A t)) hcont hsym a b hneq
  refine ⟨t, ?_⟩
  have hker : LinearMap.ker (A t).toEuclideanLin ≠ ⊥ := by
    intro h
    exact hv (LinearMap.ker_eq_bot'.mp h v hzero)
  have hdet := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
  simpa [Matrix.toEuclideanLin, LinearMap.det_toLpLin] using hdet

end D10Review

#print axioms D10Review.det_zero_of_matrix_inertia_ne
