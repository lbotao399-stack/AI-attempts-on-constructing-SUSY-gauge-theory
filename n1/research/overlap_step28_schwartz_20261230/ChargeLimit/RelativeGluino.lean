import ChargeLimit.RelativeRatio
import Paper.Partition

/-! Massless Pfaffian criterion and exact squared ratio at all seams. -/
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

open scoped ComplexOrder
variable {V : GaugeField N}

lemma real_pf (cut : Lattice N) (hv : Regular V) :
    ((gluinoIntegral cut V 0 0).re : ℂ) = gluinoIntegral cut V 0 0 := by
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im,Complex.conj_eq_iff_im.mp (gluino_real cut V hv 0)]

lemma squared (cut : Lattice N) (hv : Regular V) :
    (((gluinoIntegral cut V 0 0).re : ℂ))^2 = (overlap cut V).det := by
  rw [real_pf cut hv,gluino_sq cut V hv,massless]

theorem relative_pf (cut : Lattice N) (hv : Regular V) :
    ratio cut (hermitianWilson cut V) =
      (((gluinoIntegral cut V 0 0).re / (gluinoIntegral cut (trivialField N) 0 0).re : ℝ)^2 : ℝ) := by
  rw [ratio_eq,physical cut hv,Complex.ofReal_pow,Complex.ofReal_div,div_pow,
    squared cut hv,squared cut trivial_regular]

theorem positive (hv : Regular V) (h : Bound cut (hermitianWilson cut V - core cut) width) :
    0 < (gluinoIntegral cut V 0 0).re := by
  have hn := invertible h
  rw [physical cut hv,← squared cut hv] at hn
  have hp := (Complex.le_def.mp (gluino_nonneg cut V hv)).1
  exact lt_of_le_of_ne hp fun he => hn (by simp [← he])

end ChargeLimit.Relative
