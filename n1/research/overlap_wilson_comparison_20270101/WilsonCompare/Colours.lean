import WilsonCompare.Fundamental

/-! Compress a symmetric conjugation identity with the actual three colour matrices. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
namespace WilsonCompare

def rotation (u : SU2) (X : Mat2) := fundamental u * X * star (fundamental u)

theorem rotation_two (u : SU2) (X : Mat2) :
    rotation (u*u) X + rotation (u⁻¹*u⁻¹) X +
      (((traceReal (fundamental u))^2 + (traceReal (fundamental u))^2 : ℝ):ℂ) • X =
    (((traceReal (fundamental u))^2 : ℝ):ℂ) • (rotation u X + rotation u⁻¹ X) + (X+X) := by
  have q := congrArg (fun M : Mat2 => star M) (quadratic u)
  dsimp only at q
  rw [star_mul,star_sub,star_smul,star_one,Complex.star_def,Complex.conj_ofReal] at q
  simp only [rotation,fund_mul,fund_inv,star_mul,star_star,Complex.ofReal_add,Complex.ofReal_pow]
  exact conjugates _ _ X _ (fundamental_add_star u) (quadratic u) q

theorem coefficient_two (u : SU2) (a b : Fin 3) :
    adjColor (u*u) a b + adjColor (u⁻¹*u⁻¹) a b +
      ((traceReal (fundamental u))^2+(traceReal (fundamental u))^2) * (if a=b then 1 else 0) =
    (traceReal (fundamental u))^2 * (adjColor u a b + adjColor u⁻¹ a b) +
      ((if a=b then 1 else 0) + (if a=b then 1 else 0)) := by
  have e := congrArg (fun M => colorCoeff M a) (rotation_two u (colorBasis b))
  simp only [colorCoeff_add,colorCoeff_smul,colorCoeff_basis,rotation] at e
  simp only [adjColor_eq_colorCoeff]
  exact e

end WilsonCompare

#print axioms WilsonCompare.rotation_two
#print axioms WilsonCompare.coefficient_two
