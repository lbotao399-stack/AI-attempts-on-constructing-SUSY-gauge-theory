import OsFiniteIntegral
import OsFiniteApprox

/-!
# Orthogonality to every finite translate kernel determines a scalar coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations)
variable [μ.IsHaarMeasure]

theorem finite_scalar (f : C(rotations,ℂ))
    (d : ∀ g : C(rotations,ℂ), FiniteShifts g → (∫ k, g k * f k ∂μ) = 0) :
    ∀ x, f x = 0 := by
  letI := spin_compact
  have c : Continuous (fun g : C(rotations,ℂ) => ∫ k, g k * f k ∂μ) :=
    (continuous_average μ).comp (continuous_id.mul continuous_const)
  have m : IsClosed {g : C(rotations,ℂ) | (∫ k, g k * f k ∂μ) = 0} :=
    isClosed_eq c continuous_const
  have y : (∫ k, star (f k) * f k ∂μ) = 0 :=
    closure_minimal (s := {g : C(rotations,ℂ) | FiniteShifts g}) (fun g a => d g a) m
      (approximation (star f))
  simp only [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow] at y
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at y
  have j := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖f k‖)
    (rotation_integrable μ (f.continuous.norm.pow 2))).mp y
  have b := ((f.continuous.norm.pow 2).ae_eq_iff_eq μ continuous_const).mp j
  intro x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun b x))

#print axioms OsReflection.finite_scalar
end OsReflection
