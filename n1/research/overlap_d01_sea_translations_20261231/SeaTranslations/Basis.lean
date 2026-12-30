import SeaHopping.Result

/-! A spin and site change of basis acts on the original binomial series, including the convention for a divergent tsum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

structure BasisMove (n : ℕ) where
  V : Op n
  leftU : star V * V = 1
  rightU : V * star V = 1

namespace BasisMove

variable (b : BasisMove n)

def actOp : Op n ≃ₐ[ℂ] Op n where
  toFun X := b.V * X * star b.V
  invFun X := star b.V * X * b.V
  left_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,b.leftU,one_mul,mul_assoc,b.leftU,mul_one]
  right_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,b.rightU,one_mul,mul_assoc,b.rightU,mul_one]
  map_mul' X Y := by
    simp only [mul_assoc]
    rw [← mul_assoc (star b.V) b.V,b.leftU,one_mul]
  map_add' X Y := by rw [mul_add,add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,b.rightU]

theorem act_eq {X Y : Op n} (h : b.V * X = Y * b.V) : b.actOp X = Y := by
  change b.V * X * star b.V = _
  rw [h,mul_assoc,b.rightU,mul_one]

theorem act_star (X : Op n) : b.actOp (star X) = star (b.actOp X) := by
  change b.V * star X * star b.V = star (b.V * X * star b.V)
  rw [star_mul,star_star,star_mul,mul_assoc]

theorem act_tsum (f : ℕ → Op n) : b.actOp (∑' i, f i) = ∑' i, b.actOp (f i) :=
  b.actOp.toLinearEquiv.toContinuousLinearEquiv.map_tsum

theorem act_one : b.actOp 1 = 1 :=
  b.act_eq (by rw [one_mul,mul_one])

theorem act_power (X : Op n) (i : ℕ) : b.actOp (X ^ i) = (b.actOp X) ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,b.act_one]
  | succ i h => rw [pow_succ,map_mul,h,pow_succ]

end BasisMove

#print axioms XuGap.SeaTranslations.BasisMove
#print axioms XuGap.SeaTranslations.BasisMove.actOp
#print axioms XuGap.SeaTranslations.BasisMove.act_eq
#print axioms XuGap.SeaTranslations.BasisMove.act_star
#print axioms XuGap.SeaTranslations.BasisMove.act_tsum
#print axioms XuGap.SeaTranslations.BasisMove.act_one
#print axioms XuGap.SeaTranslations.BasisMove.act_power

end XuGap.SeaTranslations
