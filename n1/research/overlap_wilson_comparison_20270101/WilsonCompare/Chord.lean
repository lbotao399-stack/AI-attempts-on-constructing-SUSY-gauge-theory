import WilsonCompare.ChordPolynomial

/-! Exact operator norm for the adjoint chord, including the central cases. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
namespace WilsonCompare

theorem trace_entry (u : SU2) : traceReal (fundamental u) = 2*(fundamental u 0 0).re := by
  have e := congrArg (fun A : Mat2 => A 1 1) (fundamental_form u)
  simp [traceReal,Matrix.trace,Fin.sum_univ_two,e,Complex.add_re]
  ring

theorem scalar_zero (u : SU2) (e : adMatrix u = 1) :
    4-(traceReal (fundamental u))^2 = 0 := by
  have a := adjoint_trace_real u
  rw [e,Matrix.trace_one,Complex.natCast_re,Fintype.card_fin] at a
  rw [trace_entry]
  norm_num at a
  linarith

theorem nonnegative (u : SU2) : 0 ≤ 4-(traceReal (fundamental u))^2 := by
  let r := ‖(1:Mat2)-fundamental u‖
  have e : r ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,fund_norm_one]; norm_num)
  have a : r^2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) e 2).trans (by norm_num)
  have b : r^2 = 2 - traceReal (fundamental u) := fundamental_chord_sq u
  have c : (traceReal (fundamental u)) ≤ 2 := by linarith [sq_nonneg r]
  have d : -2 ≤ traceReal (fundamental u) := by linarith
  nlinarith

theorem defect_norm (A : Mat3) : ‖defect A‖ = ‖A-1‖^2 := by
  rw [defect,Matrix.star_eq_conjTranspose,Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]

theorem chord_square (u : SU2) :
    ‖adMatrix u-1‖^2 = 4-(traceReal (fundamental u))^2 := by
  by_cases h : adMatrix u = 1
  · rw [scalar_zero u h,h,sub_self,norm_zero]
    norm_num
  have q : 0 < ‖defect (adMatrix u)‖ := by
    rw [defect_norm]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  have a := Matrix.l2_opNorm_conjTranspose_mul_self (defect (adMatrix u))
  have e (A : Mat3) : (defect A)ᴴ = defect A := by
    rw [defect,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [e,defect_quadratic,norm_smul,Complex.norm_real,Real.norm_of_nonneg (nonnegative u)] at a
  exact (defect_norm _).symm.trans (mul_right_cancel₀ q.ne' a.symm)

end WilsonCompare

#print axioms WilsonCompare.trace_entry
#print axioms WilsonCompare.scalar_zero
#print axioms WilsonCompare.nonnegative
#print axioms WilsonCompare.defect_norm
#print axioms WilsonCompare.chord_square
