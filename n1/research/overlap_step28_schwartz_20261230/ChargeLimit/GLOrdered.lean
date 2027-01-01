import ChargeLimit.GLTraceColor
import ChargeLimit.GLRoot

/-! Matrix evaluation of the two different edges and symmetric second variation of the same edge. -/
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

def ordered (A B : Two) (y : ℂ) (p q : Fin 4) :=
  if p < q then readTrace A B y else if q < p then readTrace B A y
    else (readTrace A B y + readTrace B A y)/2

lemma read_scale (a b : ℂ) (A B : Two) (y : ℂ) :
    readTrace (a • A) (b • B) y = a*b * readTrace A B y := by
  rw [readTrace,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,readTrace]
  ring

lemma ordered_scale (a b : ℂ) (A B : Two) (y : ℂ) (p q : Fin 4) :
    ordered (a • A) (b • B) y p q = a*b * ordered A B y p q := by
  simp only [ordered,read_scale]
  split_ifs <;> ring

lemma ordered_eq (c : Root) (y : ℂ) (p q : Fin 4) :
    ordered (leftColor c) (rightColor c) y p q =
      Complex.cos y - (↑(charge c) * I / 2 * order p q) * Complex.sin y := by
  rw [ordered,order,read_forward,read_reverse]
  split_ifs <;> ring

theorem transported_trace (c : Root) (x z y : ℂ) (p q : Fin 4) :
    ordered (acted x (leftColor c)) (acted z (rightColor c)) y p q =
      factor (↑(charge c)*I) (↑(charge c)*I/2*order p q) (z-x) y := by
  rw [acted_left,acted_right,ordered_scale,ordered_eq,← Complex.exp_add,factor,
    mul_sub _ z x,sub_eq_neg_add (_ * z)]

end ChargeLimit.VectorLoop
