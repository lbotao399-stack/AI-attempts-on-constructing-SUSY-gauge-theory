import ChargeLimit.GLTorus

/-! Exact exponential adjoint weights in the paper's unhalved Pauli normalization. -/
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

def acted (x : ℂ) (M : Two) := torus x * M * torus (-x)

lemma acted_right (c : Root) (x : ℂ) :
    acted x (rightColor c) = Complex.exp ((charge c:ℂ) * I * x) • rightColor c := by
  have hp : Complex.exp (2*I*x) = Complex.exp (x*I) * Complex.exp (x*I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hn : Complex.exp (-(2*I*x)) = Complex.exp (-(x*I)) * Complex.exp (-(x*I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hz := Complex.exp_add (x*I) (-(x*I))
  rw [add_neg_cancel,Complex.exp_zero] at hz
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [acted,torus,rightColor,charge,Matrix.mul_apply,Fin.sum_univ_two,neg_mul,hp,hn,
      ← mul_assoc] <;> first | ring1 | linear_combination I * hz | linear_combination -I * hz

lemma acted_left (c : Root) (x : ℂ) :
    acted x (leftColor c) = Complex.exp (-(↑(charge c) * I * x)) • leftColor c := by
  have hg (d : Root) (e : ℂ) (hd : leftColor c = e • rightColor d)
      (hc : charge d = -charge c) :
      acted x (leftColor c) = Complex.exp (-(↑(charge c)* I * x)) • leftColor c := by
    rw [hd]
    have he : acted x (e • rightColor d) = e • acted x (rightColor d) := by
      unfold acted
      rw [mul_smul_comm,smul_mul_assoc]
    rw [he,acted_right,hc,Complex.ofReal_neg,neg_mul,neg_mul,smul_comm]
  fin_cases c
  · apply hg 1 (1/2)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [leftColor,rightColor]
    simp [charge]
  · apply hg 0 (1/2)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [leftColor,rightColor]
    simp [charge]
  apply hg 2 1
  · rw [one_smul]; rfl
  simp [charge]

end ChargeLimit.VectorLoop
