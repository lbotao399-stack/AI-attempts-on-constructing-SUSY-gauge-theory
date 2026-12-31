import WilsonCompare.Factor

/-! A single forward error controls both orientations isometrically. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}
variable {W : WilsonFrame I} {V : WilsonFrame J} {i : Fin 4}

theorem reverse_error (V : WilsonFrame J) (W : WilsonFrame I) (i : Fin 4)
    (U : Matrix J I ℂ) : star (V.T i) * (V.T i * U - U * W.T i) * star (W.T i)
      = U * star (W.T i) - star (V.T i) * U := by
  rw [Matrix.mul_sub, Matrix.sub_mul,← Matrix.mul_assoc, V.shiftL,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc U, W.shiftR, Matrix.mul_one]

theorem factor (g : V.gamma i * U = U * W.gamma i) :
    V.inc i * U - U * W.inc i =
    (backward V i - minus V i) * (V.T i * U - U * W.T i) * (backward W i + minus W i) := by
  have p := plus_natural g
  have q := minus_natural p
  rw [separate (plus_error p),reverse_error,inc_formula,inc_formula,Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc U (minus W i),
    ← Matrix.mul_assoc U (plus W i),← p, ← q]
  abel

theorem unit_rect (A : Matrix J J ℂ) (U : Matrix J I ℂ)
    (e : star A * A = 1) : ‖A * U‖ = ‖U‖ := by
  have v := Matrix.l2_opNorm_conjTranspose_mul_self (A*U)
  rw [Matrix.star_eq_conjTranspose] at e
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,
    e,Matrix.one_mul,Matrix.l2_opNorm_conjTranspose_mul_self] at v
  nlinarith [norm_nonneg (A*U),norm_nonneg U]

theorem rect_unit (A : Matrix I I ℂ) (U : Matrix J I ℂ)
    (e : star A * A = 1) : ‖U * A‖ = ‖U‖ := by
  have h : star (star A) * star A = 1 := by rw [star_star]; exact Matrix.mul_eq_one_comm.mp e
  rw [← Matrix.l2_opNorm_conjTranspose (U*A),Matrix.conjTranspose_mul,
    ← Matrix.star_eq_conjTranspose A, unit_rect _ _ h, Matrix.l2_opNorm_conjTranspose]

theorem inc_norm_error (g : V.gamma i * U = U * W.gamma i) :
    ‖V.inc i * U - U * W.inc i‖ = ‖V.T i * U - U * W.T i‖ := by
  rw [factor g, rect_unit _ _ (right_branch W i),unit_rect _ _ (left_branch V i)]

end WilsonCompare

#print axioms WilsonCompare.reverse_error
#print axioms WilsonCompare.factor
#print axioms WilsonCompare.unit_rect
#print axioms WilsonCompare.rect_unit
#print axioms WilsonCompare.inc_norm_error
