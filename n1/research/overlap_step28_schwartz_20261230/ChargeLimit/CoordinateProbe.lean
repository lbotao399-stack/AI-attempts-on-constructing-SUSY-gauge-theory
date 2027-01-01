import ChargeLimit.CoordinateRow

/-! A linear readout of the first row in the tangent normalization T_a = -i σ_a/2. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

def cell (j : Fin 2) : Mat →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ 0 j).toContinuousLinearMap

def probe : Mat →L[ℝ] Vec :=
  ContinuousLinearMap.pi (![
    (-2:ℝ) • (Complex.imCLM ∘L cell 1),
    (-2:ℝ) • (Complex.reCLM ∘L cell 1),
    (-2:ℝ) • (Complex.imCLM ∘L cell 0)])

lemma x (M : Mat) : probe M 0 = -2 * (M 0 1).im := rfl
lemma y (M : Mat) : probe M 1 = -2 * (M 0 1).re := rfl
lemma z (M : Mat) : probe M 2 = -2 * (M 0 0).im := rfl

theorem injective (hg : hemisphere g) (hh : hemisphere h)
    (e : probe g.val = probe h.val) : g = h := by
  have a := congrFun e 0
  have b := congrFun e 1
  have d := congrFun e 2
  rw [x,x] at a
  rw [y,y] at b
  rw [z,z] at d
  apply recover hg hh (by linarith)
  exact Complex.ext (by linarith) (by linarith)

lemma unity : probe 1 = 0 := by
  funext a
  fin_cases a
  · change -2 * ((1:Mat) 0 1).im = 0
    simp
  · change -2 * ((1:Mat) 0 1).re = 0
    simp
  change -2 * ((1:Mat) 0 0).im = 0
  simp

lemma gen (v : Vec) : probe (Tree.gen v) = v := by
  have a0 : pauli 0 = !![0,1;1,0] := rfl
  have a1 : pauli 1 = !![0,-Complex.I;Complex.I,0] := rfl
  have a2 : pauli 2 = !![1,0;0,-1] := rfl
  funext a
  fin_cases a
  · change probe (Tree.gen v) 0 = v 0
    rw [x]
    norm_num [Tree.gen,Fin.sum_univ_three,a0,a1,a2,Complex.mul_im,Complex.mul_re]
    ring
  · change probe (Tree.gen v) 1 = v 1
    rw [y]
    norm_num [Tree.gen,Fin.sum_univ_three,a0,a1,a2,Complex.mul_im,Complex.mul_re]
    ring
  change probe (Tree.gen v) 2 = v 2
  rw [z]
  norm_num [Tree.gen,Fin.sum_univ_three,a0,a1,a2,Complex.mul_im,Complex.mul_re]
  ring

end Coordinates

end ChargeLimit.Chart
