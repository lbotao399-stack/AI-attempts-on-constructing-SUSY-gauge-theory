import ChargeLimit.GLLeading

/-! The transverse rotation is a rank-two skew generator with trace-square minus two. -/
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

def plane (i j : Fin 4) : Mat Pol Pol := single j i 1 - single i j 1

lemma plane_apply (i j a b : Fin 4) :
    plane i j a b = inc a j * inc b i - inc b j * inc a i := by
  simp only [plane,Matrix.sub_apply,Matrix.single_apply,inc]
  split_ifs <;> grind

lemma plane_trace (e : i ≠ j) : trace (plane i j) = 0 := by
  simp [plane,e,e.symm]

lemma plane_square (e : i ≠ j) : trace (plane i j * plane i j) = -2 := by
  rw [plane,sub_mul,trace_sub,trace_single_mul,trace_single_mul]
  simp [e,e.symm]
  ring

lemma mode_apply (s : ℝ) (j a : Fin 4) :
    ↑((s • axis j) a) = (s:ℂ) * inc a j := by
  rw [PiLp.smul_apply,smul_eq_mul,Annulus.axis,PiLp.single_apply]
  by_cases h : a = j <;> simp [inc,h]

end ChargeLimit.VectorLoop
