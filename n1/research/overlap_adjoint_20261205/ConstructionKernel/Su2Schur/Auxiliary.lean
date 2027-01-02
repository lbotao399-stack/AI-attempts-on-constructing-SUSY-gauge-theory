import Su2Schur.Ordered
import Su2Joint.Transfer

/-! The precision-three noise equation and the derivative in the retained and integrated variables. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


def precision (n : ℕ) : Op n := (3:ℂ) • charge

theorem skew_precision (n : ℕ) : (precision n)ᵀ = -precision n := by
  rw [precision,Matrix.transpose_smul,contact_transpose,smul_neg]

theorem contact_precision (z : Test (Slot n)) :
    contactForm n (z ᵥ* precision n) = (-3:ℂ) • Occupied.pairing z := by
  apply LinearMap.ext
  intro v
  rw [contact_read,inverse_charge,Matrix.vecMul_vecMul,precision,Matrix.smul_mul,
    show charge (n:=n) * charge = -(1:Op n) by rw [← charge_inverse,Matrix.neg_mul,neg_neg],
    smul_neg,← neg_smul]
  change z ᵥ* ((-3:ℂ) • (1:Op n)) ⬝ᵥ v = (-3:ℂ) * (z ⬝ᵥ v)
  have he : z ᵥ* ((-3:ℂ) • (1:Op n)) = (-3:ℂ) • z := by
    funext j
    simp [Matrix.vecMul,dotProduct,Matrix.one_apply,mul_comm]
  rw [he,smul_dotProduct,smul_eq_mul]

variable (J : Matrix (Slot n) (Slot l) ℂ)

theorem push_derivative (v : Test (Slot l)) (p : Bra (Slot n)) :
    contractLeft (Occupied.pairing v) (pull J (1/3) p) =
      pull J (1/3) (contractLeft (Occupied.pairing (v ᵥ* Jᵀ)) p) := by
  have he : (Occupied.pairing v).comp J.vecMulLinear =
      Occupied.pairing (v ᵥ* Jᵀ) := by
    apply LinearMap.ext
    intro u
    change v ⬝ᵥ (u ᵥ* J) = (v ᵥ* Jᵀ) ⬝ᵥ u
    rw [← Matrix.mulVec_transpose,Matrix.dotProduct_mulVec]
  rw [pull_apply,delete_linear,he,pull_apply]
  exact congrArg (ExteriorAlgebra.map J.vecMulLinear)
    (changeForm_contractLeft (contact_alternating n (-(1/3))) _ _).symm

theorem pull_grade (p : Bra (Slot n)) :
    involute (pull J (1/3) p) = pull J (1/3) (involute p) := by
  rw [pull_apply,grade_map,← wick_parity,pull_apply]

theorem push_precision (z : Test (Slot n)) (p : Bra (Slot n)) :
    pull J (1/3) (gen (z ᵥ* precision n) * p) =
      gen (z ᵥ* precision n ᵥ* J) * pull J (1/3) p -
      pull J (1/3) (contractLeft (Occupied.pairing z) p) := by
  rw [pull_rule,contact_precision,map_smul,LinearMap.smul_apply,map_smul,smul_smul,
    show (1/3:ℂ)*(-3) = -1 by norm_num,neg_one_smul,sub_eq_add_neg]

end XuGap.Su2Construction.Schur
end
