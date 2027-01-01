import Su2Block.Tree
import XuGap.EquationUnits

/-! Real adjoint transports make the adjoint and transpose identical. Spin compatibility and the inverse charge are exact on both lattices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open SeaRoots

variable (U : Config (n*3))

theorem average_transpose : (average U)ᴴ = (average U)ᵀ := by
  have h : (frame (transport U))ᴴ = (frame (transport U))ᵀ :=
    (Matrix.transpose_injective (frame_transpose _ |>.trans (Matrix.transpose_transpose _).symm))
  rw [average,Matrix.conjTranspose_mul,h,collapse_real,Matrix.transpose_mul]

theorem average_orthogonal : average U * (average U)ᴴ = 1 := by
  rw [average,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (collapse n),
    ← Matrix.star_eq_conjTranspose,cancel_right,Matrix.mul_one,collapse_real,collapse_orthogonal]

theorem average_spin (A : Matrix (Fin 4) (Fin 4) ℂ) :
    average U * liftSpin (n:=n*3) A = liftSpin (n:=n) A * average U := by
  rw [average,Matrix.mul_assoc,with_spin,← Matrix.mul_assoc,collapse_spin,Matrix.mul_assoc]

theorem average_charge :
    average U * (charge (n:=n*3))⁻¹ * (average U)ᵀ = (charge (n:=n))⁻¹ := by
  have h (k : ℕ) : (charge (n:=k))⁻¹ = -charge := Matrix.inv_eq_left_inv charge_inverse
  rw [h,h,Matrix.mul_neg,Matrix.neg_mul,charge,average_spin,Matrix.mul_assoc,
    ← average_transpose,average_orthogonal,Matrix.mul_one]
  rfl

theorem average_chir :
    average U * chir (n:=n*3) = chir (n:=n) * average U := average_spin U _

end XuGap.Su2Construction.Block
end
