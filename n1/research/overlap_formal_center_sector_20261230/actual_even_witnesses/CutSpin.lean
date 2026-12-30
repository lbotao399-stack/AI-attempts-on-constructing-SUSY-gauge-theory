import Sector

/-! Algebra of the proposed quadratic spin block in flat/deformation.md (2).
This evaluates the displayed matrix, without asserting that it is a Taylor
coefficient of any lattice family. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def cutTheta (N : Side) := Real.pi / N.val

def cutG (N : Side) (L : Finset Axis) : Op SpinIdx :=
  ∑ i ∈ L, Real.sin (cutTheta N) • gammaOp i

def cutW (N : Side) (L : Finset Axis) : ℝ :=
  -1 + L.card * (1 - Real.cos (cutTheta N))

def cutR (N : Side) (L : Finset Axis) : ℝ :=
  Real.sqrt (cutW N L ^ 2 + L.card * Real.sin (cutTheta N) ^ 2)

def cutFactor (N : Side) (L : Finset Axis) : ℝ :=
  (1 + 2 / (cutR N L + cutW N L)) / (2 * (1 + cutR N L)^2)

def cutLambda (N : Side) (L : Finset Axis) : ℝ :=
  Real.sqrt L.card * Real.sin (cutTheta N) * cutFactor N L

def cutS2 (N : Side) (L : Finset Axis) (a b : Axis) : Op SpinIdx :=
  cutFactor N L • (cutG N L * gammaOp a * gammaOp b)

theorem cut_sin_pos (N : Side) (hn : 2 ≤ N.val) : 0 < Real.sin (cutTheta N) := by
  have h : (1:ℝ) < N.val := by exact_mod_cast hn
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (nPos N))
    (div_lt_self Real.pi_pos h)

theorem cut_rw_pos (N : Side) (L : Finset Axis) (hn : 2 ≤ N.val) (hL : L.Nonempty) :
    0 < cutR N L + cutW N L := by
  have s := cut_sin_pos N hn
  have h : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr hL
  have lt : cutW N L ^ 2 < cutW N L ^ 2 + L.card * Real.sin (cutTheta N) ^ 2 :=
    lt_add_of_pos_right _ (by positivity)
  have e := Real.sqrt_lt_sqrt (sq_nonneg _) lt
  rw [Real.sqrt_sq_eq_abs] at e
  exact neg_lt_iff_pos_add.mp (lt_of_le_of_lt (neg_le_abs _) e)

theorem cutLambda_pos (N : Side) (L : Finset Axis) (hn : 2 ≤ N.val) (hL : L.Nonempty) :
    0 < cutLambda N L := by
  have s := cut_sin_pos N hn
  have h : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr hL
  have r : 0 ≤ cutR N L := Real.sqrt_nonneg _
  have p := cut_rw_pos N L hn hL
  unfold cutLambda cutFactor
  positivity

theorem cutG_star (N : Side) (L : Finset Axis) : star (cutG N L) = cutG N L := by
  simp only [cutG,star_sum,star_smul,star_trivial,(gammaAdj _).star_eq]

theorem cutG_swap (N : Side) (L : Finset Axis) (a : Axis) (ha : a ∉ L) :
    gammaOp a * cutG N L = -(cutG N L * gammaOp a) := by
  rw [cutG,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne : a ≠ i := fun h => ha (h ▸ hi)
  rw [Matrix.mul_smul,Matrix.smul_mul,gammaSwap a i ne,smul_neg]

theorem cutG_square (N : Side) (L : Finset Axis) :
    cutG N L * cutG N L = ((L.card : ℝ) * Real.sin (cutTheta N) ^ 2) • (1 : Op SpinIdx) := by
  induction L using Finset.induction_on with
  | empty => simp [cutG]
  | @insert a L ha ih =>
    have ins : cutG N (insert a L) = Real.sin (cutTheta N) • gammaOp a + cutG N L :=
      Finset.sum_insert ha
    rw [ins,add_mul,mul_add,mul_add,ih,Matrix.smul_mul,Matrix.mul_smul,gammaOne,
      Matrix.smul_mul,Matrix.mul_smul,cutG_swap N L a ha,smul_neg,smul_smul,
      Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,sq,add_smul]
    abel

theorem cutS2_gram (N : Side) (L : Finset Axis) (a b : Axis) :
    (cutS2 N L a b)ᴴ * cutS2 N L a b = cutLambda N L ^ 2 • (1 : Op SpinIdx) := by
  have gg : star (cutG N L * gammaOp a * gammaOp b) * (cutG N L * gammaOp a * gammaOp b) =
      ((L.card : ℝ) * Real.sin (cutTheta N) ^ 2) • (1 : Op SpinIdx) := by
    rw [star_mul,star_mul,cutG_star,(gammaAdj a).star_eq,(gammaAdj b).star_eq,
      mul_assoc,mul_assoc (gammaOp a) (cutG N L),
      ← mul_assoc (cutG N L) _ (gammaOp b),← mul_assoc (cutG N L),cutG_square,
      Matrix.smul_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,gammaOne,
      one_mul,Matrix.mul_smul,gammaOne]
  rw [← Matrix.star_eq_conjTranspose,cutS2,star_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,gg,smul_smul,smul_smul,
    cutLambda,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  ring

theorem cutS2_det (N : Side) (L : Finset Axis) (a b : Axis) (hn : 2 ≤ N.val)
    (hL : L.Nonempty) : (cutS2 N L a b).det ≠ 0 := by
  intro hz
  have q := congrArg Matrix.det (cutS2_gram N L a b)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_smul_of_tower,Matrix.det_one] at q
  exact (smul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (cutLambda_pos N L hn hL).ne'))
    one_ne_zero) q.symm

theorem cutS2_skew (N : Side) (L : Finset Axis) (a b : Axis)
    (ha : a ∉ L) (hb : b ∉ L) (hab : a ≠ b) :
    (cutS2 N L a b)ᴴ = -cutS2 N L a b := by
  rw [← Matrix.star_eq_conjTranspose,cutS2,star_smul,star_trivial,star_mul,star_mul,
    cutG_star,(gammaAdj a).star_eq,(gammaAdj b).star_eq,cutG_swap N L a ha,
    mul_neg,← mul_assoc,cutG_swap N L b hb,neg_mul,neg_neg,mul_assoc,gammaSwap b a hab.symm,
    mul_neg,← mul_assoc,smul_neg]

#print axioms cut_sin_pos
#print axioms cut_rw_pos
#print axioms cutLambda_pos
#print axioms cutG_star
#print axioms cutG_swap
#print axioms cutG_square
#print axioms cutS2_gram
#print axioms cutS2_det
#print axioms cutS2_skew
end Actual1655.EvenFlux
