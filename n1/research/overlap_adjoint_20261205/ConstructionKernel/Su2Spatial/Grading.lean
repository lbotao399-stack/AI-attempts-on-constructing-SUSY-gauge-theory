import Su2Spatial.CellContacts

/-! The exchange factor follows in the exterior algebra before integration, with no disjointness restriction on the supports. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {I : Type}

theorem move_generator (x : Test I) (v : Fin k → Test I) :
    gen x * blade v = ((-1:ℂ)^k) • (blade v * gen x) := by
  induction k with
  | zero => simp [blade_nil]
  | succ k ih =>
    have h : gen x * gen (v 0) = -(gen (v 0) * gen x) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [blade_head,← mul_assoc,h,neg_mul,mul_assoc,ih,mul_smul_comm,pow_succ,
      mul_neg_one,neg_smul,mul_assoc]

theorem move_blade (x : Fin d → Test I) (v : Fin k → Test I) :
    blade x * blade v = ((-1:ℂ)^(d*k)) • (blade v * blade x) := by
  induction d with
  | zero => simp [blade_nil]
  | succ d ih =>
    rw [blade_head x,mul_assoc,ih,mul_smul_comm,← mul_assoc,move_generator,smul_mul_assoc,
      smul_smul,Nat.succ_mul,pow_add,mul_assoc]

theorem graded_local (a c : BoxScalar) (x : Fin d → CoverSlot) (v : Fin k → CoverSlot) :
    localWord a x * localWord c v = ((-1:ℂ)^(d*k)) • (localWord c v * localWord a x) := by
  funext r U
  simp only [Pi.mul_apply,Pi.smul_apply,localWord,insertion,smul_mul_assoc,mul_smul_comm]
  rw [move_blade,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

end Thermal.Su2Construction
end
