import SeaZero.Basis

/-! Real interpolation coordinates and their removable difference quotients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open Polynomial

theorem factor_real (d : ℕ) (i : Fin (d+1)) (m : ℝ) :
    ((factor d i m).re : ℂ) = factor d i m := by
  let r := ∏ j ∈ Finset.univ.erase i, (grid i.val - grid j.val)⁻¹ * (m-grid j.val)
  have eq : factor d i m = (r : ℂ) := by
    simp only [factor,weights,Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,
      eval_sub,eval_X,eval_C,r, Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_sub]
  rw [eq,Complex.ofReal_re]

def slopeFactor (d : ℕ) (i : Fin (d+1)) (m : ℝ) : ℂ :=
  (weights d i).divX.eval (m:ℂ)

theorem slope_cont (d : ℕ) (i : Fin (d+1)) : Continuous (slopeFactor d i) :=
  (weights d i).divX.continuous.comp Complex.continuous_ofReal

theorem factor_sub (d : ℕ) (i : Fin (d+1)) (m : ℝ) :
    factor d i m - factor d i 0 = (m:ℂ) * slopeFactor d i m := by
  have e := congrArg (eval (m:ℂ)) (X_mul_divX_add (weights d i))
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at e
  rw [factor,factor,Complex.ofReal_zero,← e,add_sub_cancel_right]
  rfl

variable (r : FixedRegulator)

theorem coordinate_real (i : Fin (depth r+1)) (m : ℝ) :
    ((coordinate r i m).re : ℂ) = coordinate r i m := by
  have e : coordinate r i m =
      (((factor _ i m).re * (stage r i.val).Z.re / volume r m : ℝ) : ℂ) := by
    rw [coordinate,Complex.ofReal_div,Complex.ofReal_mul,factor_real]
  rw [e,Complex.ofReal_re]

def slopeZ (m : ℝ) : ℝ :=
  (∑ i : Fin (slotCount r.geometry.n/2+1), slopeFactor _ i m * (stage r i.val).Z).re

theorem slopeZ_continuous : Continuous (slopeZ r) :=
  Complex.continuous_re.comp (continuous_finset_sum _ (fun i _ =>
    (slope_cont _ i).mul continuous_const))

theorem volume_sub (m : ℝ) : volume r m - volume r 0 = m * slopeZ r m := by
  rw [volume,volume,← Complex.sub_re,denominator_grid r m,denominator_grid r 0,
    ← Finset.sum_sub_distrib, slopeZ,← Complex.re_ofReal_mul, Finset.mul_sum]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,factor_sub,mul_assoc]

#print axioms XuGap.SeaZero.factor_real
#print axioms XuGap.SeaZero.slopeFactor
#print axioms XuGap.SeaZero.slope_cont
#print axioms XuGap.SeaZero.factor_sub
#print axioms XuGap.SeaZero.coordinate_real
#print axioms XuGap.SeaZero.slopeZ
#print axioms XuGap.SeaZero.slopeZ_continuous
#print axioms XuGap.SeaZero.volume_sub

end XuGap.SeaZero
