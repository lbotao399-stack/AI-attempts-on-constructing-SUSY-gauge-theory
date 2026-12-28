import XuGap.TupleFrame
import XuGap.WilsonNorm
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Equality of Wilson kernels, including the sign of the negative mass
-/

noncomputable section
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem tupleConfig_direction (U : BoxGauge n) (i : Fin 4) :
    wilsonLap (tupleConfig n U) i +
      ActualFiniteSU2OverlapU01.liftSpin (gammaSpin i) * wilsonDiff (tupleConfig n U) i =
      tupleOp n ((physicalFrame U).direction i) := by
  rw [wilsonLap,wilsonDiff,tupleConfig_shift,tupleSpin_lift _ _ (spinNumber_gamma i),
    SpinTransport.direction,SpinTransport.first,SpinTransport.second]
  simp only [← Complex.coe_smul (1/2 : ℝ), Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_add,map_sub,map_one,map_mul,map_smul,tupleOp_star]
  rfl

theorem tupleConfig_wilson (U : BoxGauge n) :
    wilsonX (tupleConfig n U) = tupleOp n (physicalFrame U).negativeWilson := by
  simp only [wilsonX,tupleConfig_direction,SpinTransport.negativeWilson,map_add,map_neg,map_one,map_sum]

theorem tupleConfig_kernel (U : BoxGauge n) :
    wilsonH (tupleConfig n U) = tupleOp n (physicalFrame U).kernel := by
  rw [wilsonH,tupleConfig_wilson,tupleSpin_chir,SpinTransport.kernel,map_mul]
  rfl

theorem wilson_spectral_ceiling {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (F : SpinTransport S) {r : ℝ} (hr : r ∈ spectrum ℝ F.kernel) : r^2 ≤ 49 := by
  have hu := spectrum.norm_le_norm_of_mem hr
  rw [Real.norm_eq_abs,SpinTransport.kernel,
    CStarRing.norm_mem_unitary_mul _ F.grade_unitary] at hu
  nlinarith [F.wilson_norm,sq_abs r,abs_nonneg r]

end XuGap

#print axioms XuGap.tupleConfig_direction
#print axioms XuGap.tupleConfig_wilson
#print axioms XuGap.tupleConfig_kernel
#print axioms XuGap.wilson_spectral_ceiling
