import ChargeLimit.GLWeight
import Paper.Vary

/-! The diagonal complexification restricts to the article's third arc. Two root vectors and the Cartan line use the trace-dual basis. -/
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

abbrev Two := Mat (Fin 2) (Fin 2)
abbrev Root := Fin 3

def torus (x : ℂ) : Two :=
  !![Complex.exp (x*I), 0; 0, Complex.exp (-(x*I))]

def charge : Root → ℝ := ![2,-2,0]

def rightColor : Root → Two :=
  ![!![0,2*I;0,0], !![0,0;2*I,0], !![I,0;0,-I]]

def leftColor : Root → Two :=
  ![!![0,0;I,0], !![0,I;0,0], !![I,0;0,-I]]

lemma color_dual (a b : Root) :
    -trace (leftColor a * rightColor b)/2 = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,leftColor,rightColor,
      mul_assoc,Complex.I_mul_I] <;> linear_combination -Complex.I_sq

lemma torus_mul (x y : ℂ) : torus x * torus y = torus (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus,Matrix.mul_apply,Fin.sum_univ_two,
    add_mul,Complex.exp_add]
  ring

lemma torus_zero : torus 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus]

lemma torus_real (t : ℝ) : torus t = (Paper.arc 2 t).val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus,Paper.arc,Paper.pauli,
    Complex.exp_mul_I,← neg_mul] <;> ring

end ChargeLimit.VectorLoop
