import WilsonCompare.Chord
import IndexTransport.Commutator

/-! The sharp adjoint bound at the identity and between arbitrary links. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
namespace WilsonCompare

theorem chord_formula (u : SU2) :
    ‖adMatrix u-1‖^2 =
      4*‖(1:Mat2)-fundamental u‖^2 - (‖(1:Mat2)-fundamental u‖^2)^2 := by
  rw [chord_square, fundamental_chord_sq]
  ring

theorem chord_le (u : SU2) : ‖adMatrix u-1‖ ≤ 2*‖(1:Mat2)-fundamental u‖ := by
  nlinarith [chord_formula u, sq_nonneg (‖(1:Mat2)-fundamental u‖^2),
    norm_nonneg ((1:Mat2)-fundamental u)]

theorem fund_difference (u v : SU2) :
    ‖fundamental u - fundamental v‖ = ‖(1:Mat2)-fundamental (u⁻¹*v)‖ := by
  rw [← unit_mul (fundamental u) ((1:Mat2)-fundamental (u⁻¹*v)) (fund_unitaryL u),
    fund_mul, fund_inv, mul_sub, mul_one, ← mul_assoc, fund_unitaryR, one_mul]

theorem ad_difference (u v : SU2) :
    ‖adMatrix u - adMatrix v‖ = ‖adMatrix (u⁻¹*v)-1‖ := by
  rw [norm_sub_rev (adMatrix (u⁻¹*v)), ← unit_mul (adMatrix u)
    (1-adMatrix (u⁻¹*v)) (adjoint_unitaryL u), adjoint_mul, adjoint_inverse, mul_sub,
    mul_one, ← mul_assoc, adjoint_unitaryR, one_mul]

theorem distance (u v : SU2) :
    ‖adMatrix u-adMatrix v‖ ≤ 2*‖fundamental u-fundamental v‖ := by
  rw [ad_difference,fund_difference]
  exact chord_le _

end WilsonCompare

#print axioms WilsonCompare.chord_formula
#print axioms WilsonCompare.chord_le
#print axioms WilsonCompare.fund_difference
#print axioms WilsonCompare.ad_difference
#print axioms WilsonCompare.distance
