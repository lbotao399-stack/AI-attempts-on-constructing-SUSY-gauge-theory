import ChargeLimit.RelativeBound
import ChargeLimit.PressureDet

/-! A determinant bound with the dimension exactly canceled by normalization. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

lemma shifted_square (E : FieldOp N) :
    Pressure.size (1 + E) - Fintype.card (Component N) =
      2 * (Matrix.trace E).re + hs E ^ 2 := by
  rw [Schatten.square,Pressure.size_trace,Pressure.size_trace,star_add,star_one,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_add,Matrix.trace_one,Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose,Complex.star_def]
  simp only [Complex.add_re,Complex.conj_re,Complex.natCast_re]
  ring

theorem Bound.det (h : Bound cut E a) :
    ‖Matrix.det (1 + E * green cut)‖ ≤ Real.exp (a + a^2/2) := by
  refine (Pressure.det_exp _).trans (Real.exp_le_exp.mpr ?_)
  rw [shifted_square]
  have ht := (Complex.re_le_norm _).trans h.trace
  have hu := pow_le_pow_left₀ (Schatten.nonneg _) h.relative 2
  linarith only [ht,hu]

theorem Bound.unit (h : Bound cut E a) (ha : a < 1) :
    IsUnit (1 + E * green cut) := by
  have he := ((Schatten.operator _).trans h.relative).trans_lt ha
  have hu := isUnit_one_sub_of_norm_lt_one (show ‖-(E * green cut)‖ < 1 by
    rwa [norm_neg])
  rwa [sub_neg_eq_add] at hu

end ChargeLimit.Relative
