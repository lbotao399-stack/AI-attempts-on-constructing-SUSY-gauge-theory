import ChargeLimit.GLTorus

/-! Both orders of two charged insertions into the Wilson trace, with the negative one-half from the action. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}

def readTrace (A B : Two) (y : ℂ) := -trace (A * B * torus y) / 2

lemma read_forward (c : Root) (y : ℂ) :
    readTrace (leftColor c) (rightColor c) y =
      Complex.cos y - ↑(charge c) * I/2 * Complex.sin y := by
  have hd : Complex.exp (-(y*I)) = Complex.cos y - Complex.sin y * I := by
    rw [← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  fin_cases c <;> simp [readTrace,torus,Matrix.trace_fin_two,
    leftColor,rightColor,charge,hd,Complex.exp_mul_I] <;> ring_nf <;>
    simp only [Complex.I_sq,Complex.I_pow_three] <;> ring

lemma read_reverse (c : Root) (y : ℂ) :
    readTrace (rightColor c) (leftColor c) y =
      Complex.cos y + ↑(charge c) * I/2 * Complex.sin y := by
  have hd : Complex.exp (-(y*I)) = Complex.cos y - Complex.sin y * I := by
    rw [← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  fin_cases c <;> simp [readTrace,torus,Matrix.trace_fin_two,
    leftColor,rightColor,charge,hd,Complex.exp_mul_I] <;> ring_nf <;>
    simp only [Complex.I_sq,Complex.I_pow_three] <;> ring

end ChargeLimit.VectorLoop
