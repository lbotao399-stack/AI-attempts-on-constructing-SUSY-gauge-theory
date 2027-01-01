import ChargeLimit.ScreenPolar
import ChargeLimit.ChannelColor
import Paper.Smooth

/-! The physical generator and Casimir trace for the third color direction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix Channel.Color

abbrev Color := Matrix (Fin 3) (Fin 3) ℂ

def L : Color := -plane 0 1

lemma L_star : star L = -L := by
  change Lᴴ = _
  simp [L,plane,Matrix.conjTranspose_single]

lemma L_trace : trace (L * L) = -2 := by
  norm_num [trace,Matrix.mul_apply,Fin.sum_univ_three,L,plane,Matrix.single_apply,
    show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide]

def rotation (s t : ℝ) := Paper.adjoint (Tree.axis 2 s t)

lemma rotation_zero (s : ℝ) : rotation s 0 = 1 := by
  simp [rotation,Tree.axis,Adapter.old,arc_zero,adjoint_one]

lemma rotation_add (s t u : ℝ) : rotation s (t+u) = rotation s t * rotation s u := by
  simp only [rotation,Tree.axis,Adapter.old,mul_add,arc_add,adjoint_mul]

lemma rotation_deriv (s : ℝ) : HasDerivAt (rotation s) (s • L) 0 := by
  have h : HasDerivAt (fun t => Paper.adjoint (arc 2 t)) (gen 2)
      ((-1/2:ℝ) * (s*0)) := by
    rw [mul_zero,mul_zero]
    exact matrix_deriv (differentiated 2)
  have ht := h.scomp (0:ℝ) (((hasDerivAt_id' (0:ℝ)).const_mul s).const_mul (-1/2))
  apply ht.congr_deriv
  rw [gen₂,mul_one,L]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,Matrix.neg_apply,smul_eq_mul]
  push_cast
  ring

end ChargeLimit.Screening
