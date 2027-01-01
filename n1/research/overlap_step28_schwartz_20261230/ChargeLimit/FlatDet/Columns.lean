import ChargeLimit.FlatDet.Log
import ChargeLimit.MassGram

/-! The column norm of the product in an orthonormal basis controls the corresponding diagonal trace contribution. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

def col (F : Matrix n n ℂ) (i : n) := Minor.energy (F.col i)

omit [DecidableEq n] in
lemma col_nn (F : Matrix n n ℂ) (i : n) : 0 ≤ col F i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
lemma col_eq (F : Matrix n n ℂ) (i : n) : (star F * F) i i = (col F i : ℂ) := by
  change star (F.col i) ⬝ᵥ (F.col i) = _
  exact MassBound.squared _

lemma orthonormal (hu : star U * U = 1) (i : n) : col U i = 1 := by
  apply Complex.ofReal_injective
  rw [← col_eq,hu,Matrix.one_apply_eq,Complex.ofReal_one]

lemma trace_column (hu : star U * U = 1) (F : Matrix n n ℂ) (i : n) :
    ((star U * F) i i).re ≤ Real.sqrt (col F i) := by
  have he := Schatten.pair (fun j => star (U j i)) (fun j => F j i)
  simp only [norm_star] at he
  change _ ≤ Real.sqrt (col U i) * Real.sqrt (col F i) at he
  rw [orthonormal hu,Real.sqrt_one,one_mul] at he
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  exact (Complex.re_le_norm _).trans he

omit [DecidableEq n] in
lemma real_col (x : ℝ) (F : Matrix n n ℂ) (i : n) :
    col (x • F) i = x^2 * col F i := by
  simp only [col,Minor.energy,Matrix.col,Matrix.transpose_apply,Matrix.smul_apply,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

lemma stretch (hu : star U * U = 1) (h : A * F = 1) (ha : ‖m • A‖ ≤ 1) (i : n) :
    m ≤ Real.sqrt (col (F * U) i) := by
  have he := Minor.energy_iff.mp ha ((F * U).col i)
  change col ((m • A) * (F * U)) i ≤ _ at he
  rw [← Matrix.mul_assoc,smul_mul_assoc,h,smul_mul_assoc,Matrix.one_mul,real_col,orthonormal hu,mul_one] at he
  exact Real.le_sqrt_of_sq_le he

end ChargeLimit.FlatDet
