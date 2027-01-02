import ExactContacts.ChartDistance
import ExactContacts.Obstruction

/-!
# An alternating trial at the actual inverse square root of the coupling plus one
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem scaled_link (p : 1 ≤ R) :
    ∃ u : SU2, ‖(1:Mat2)-fundamental u‖ ≤ 2/R ∧
      1/R^2 ≤ 4-traceReal (fundamental u)^2 := by
  let q : Fin 4 → ℝ := ![1,0,1/(2*R),0]
  have e : radiusSq q = 1+(1/(2*R))^2 := by
    rw [radiusSq,Fin.sum_univ_four, show q 0 = 1 from rfl,show q 1 = 0 from rfl,
      show q 2 = 1/(2*R) from rfl, show q 3 = 0 from rfl]
    ring
  have j : 0 < radiusSq q := by rw [e]; positivity
  have b := step_chord q j
  rw [e,show q 1 = 0 from rfl,show q 2 = 1/(2*R) from rfl,show q 3 = 0 from rfl,
      show 4*((0:ℝ)^2+(1/(2*R))^2+0^2) = 1/R^2 by ring] at b
  have k : 1/R^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ p)
  let z := ‖(1:Mat2)-fundamental (step q)‖^2
  have w : z ≤ 1/R^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans_eq b
  have v : 1/R^2 ≤ 2*z := by
    refine b.ge.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have c : 1/(2*R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [show 0 ≤ 1/(2*R) by positivity]
  refine ⟨step q,?_,?_⟩
  · rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),div_pow]
    exact w.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have a : z = 2-traceReal (fundamental (step q)) := fundamental_chord_sq _
  have t : 0 ≤ z := sq_nonneg _
  apply v.trans
  rw [show traceReal (fundamental (step q)) = 2-z by linarith only [a]]
  nlinarith only [t,w.trans k]

end ExactContacts.Fluctuation
