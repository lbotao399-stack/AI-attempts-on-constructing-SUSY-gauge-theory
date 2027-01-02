import Su2Scalar.Subtraction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Jacobi's formula on an affine line, obtained by transporting the linear coefficient at the identity. No normality hypothesis. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

open Polynomial

theorem det_eval (A : Matrix I I ℂ) (z : ℂ) :
    eval z (1 + (X:ℂ[X]) • A.map C).det = (1 + z • A).det := by
  change evalRingHom z _ = _
  rw [RingHom.map_det,map_add,map_one]
  congr 2
  ext i j
  change eval z ((X:ℂ[X]) * C (A i j)) = z * A i j
  rw [eval_mul,eval_X,eval_C]

theorem det_start (A : Matrix I I ℂ) :
    HasDerivAt (fun z : ℂ => (1 + z • A).det) A.trace 0 := by
  have hh := (1 + (X:ℂ[X]) • A.map C).det.hasDerivAt 0
  simp only [Matrix.derivative_det_one_add_X_smul,det_eval] at hh
  exact hh

theorem det_jacobi (A : Matrix I I ℂ) (z : ℂ) (h : IsUnit (1 - z • A)) :
    HasDerivAt (fun w : ℂ => (1 - w • A).det)
      (-(1 - z • A).det * ((1 - z • A)⁻¹ * A).trace) z := by
  let B := 1 - z • A
  have hi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have he : (fun w : ℂ => (1 - w • A).det) =
      fun w : ℂ => B.det * (1 + (z-w) • (B⁻¹ * A)).det := by
    funext w
    rw [← Matrix.det_mul,mul_add,mul_one,mul_smul_comm,← mul_assoc,hi,one_mul]
    unfold B
    rw [sub_smul]
    abel_nf
  rw [he]
  have hd := ((det_start (B⁻¹ * A)).comp_of_eq z ((hasDerivAt_id' z).const_sub z)
    (sub_self z).symm).const_mul B.det
  convert hd using 1
  change -B.det * _ = _
  ring

end XuGap.Su2Construction.Scalar
end
