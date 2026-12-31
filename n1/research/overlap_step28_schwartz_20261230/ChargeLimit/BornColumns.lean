import ChargeLimit.BornBlade
import ChargeLimit.BornPath

/-! The two separated current kernels in a common normalization.
The spectator is a fixed curvature pair with its spin column open. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}
open scoped Matrix.Norms.L2Operator ContDiff
variable {μ : Fin 4}

def spinLine (x : Space) := rad 2 x • slash x

def Q (M : Mat) (x : Space) := slash x * M * slash x

def axial (M : Mat) (μ : Fin 4) (x : Space) :=
  (coord x μ * rad 5 x) • Q M x

def rightLine (M : Mat) (μ : Fin 4) (x : Space) :=
  rad 4 x • (slash x * M * gamma μ)

def first (M : Mat) (μ : Fin 4) (x : Space) :=
  (2:ℂ) • axial M μ x - rightLine M μ x

def second (M : Mat) (μ : Fin 4) (x : Space) :=
  rad 4 x • (gamma μ * slash x * M)

theorem expand_T (hx : x ≠ 0) (h : k ≠ l) (μ : Fin 4) :
    gamma μ * curvature x k l * spinLine x =
      (4:ℂ) • second (gamma k * gamma l) μ x := by
  rw [curvature_sandwich hx h,spinLine,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc (gamma μ),Matrix.mul_assoc _ (slash x) (slash x),slash_square,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,second,
    smul_smul,smul_smul,smul_smul]
  congr 1
  unfold rad
  field_simp [radius_ne hx]

theorem expand_S (hx : x ≠ 0) (h : k ≠ l) (μ : Fin 4) :
    curvature x k l * gamma μ * spinLine x =
      (4:ℂ) • first (gamma k * gamma l) μ x := by
  rw [curvature_sandwich hx h,spinLine,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc _ (gamma μ),Matrix.mul_assoc _ (slash x) (gamma μ * slash x),
    ← Matrix.mul_assoc (slash x) (gamma μ),sandwich,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,first,axial,Q,rightLine]
  simp only [smul_sub,smul_smul]
  congr 2 <;> unfold rad <;> field_simp [radius_ne hx]

end ChargeLimit.Born
