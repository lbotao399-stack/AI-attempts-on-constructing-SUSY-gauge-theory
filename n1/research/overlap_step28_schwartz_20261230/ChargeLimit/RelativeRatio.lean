import ChargeLimit.RelativeOverlap
import ChargeLimit.RelativeExponential

/-! The relative determinant uses the actual finite overlap in the denominator. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

def ratio (cut : Lattice N) (A : FieldOp N) := Matrix.det (dirac A * green cut)

lemma ratio_eq (cut : Lattice N) (A : FieldOp N) :
    ratio cut A = (dirac A).det / (flat cut).det := by
  rw [ratio,Matrix.det_mul,green,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,div_eq_mul_inv]

lemma offset (cut : Lattice N) (A : FieldOp N) :
    dirac A * green cut = 1 + (dirac A - flat cut) * green cut := by
  rw [Matrix.sub_mul,Propagator.right]
  abel

lemma ratio_zero (cut : Lattice N) : ratio cut (core cut) = 1 := by
  rw [ratio,cold,Propagator.right,Matrix.det_one]

def width : ℝ := 1/1116160

lemma width_pos : 0 < width := by norm_num [width]

theorem half (h : Bound cut (A-core cut) width) :
    Bound cut (dirac A - flat cut) (1/2) := by
  exact (linear h (by norm_num [width])).mono (by norm_num [width])

theorem bounded (h : Bound cut (A-core cut) width) :
    ‖ratio cut A‖ ≤ Real.exp 1 := by
  rw [ratio,offset]
  exact (half h).det.trans (Real.exp_le_exp.mpr (by norm_num))

theorem nonzero (h : Bound cut (A-core cut) width) : ratio cut A ≠ 0 := by
  rw [ratio,offset]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp ((half h).unit (by norm_num))).ne_zero

theorem invertible (h : Bound cut (A-core cut) width) : (dirac A).det ≠ 0 := by
  have hn := nonzero h
  rw [ratio_eq] at hn
  exact fun e => hn (by rw [e,zero_div])

end ChargeLimit.Relative
