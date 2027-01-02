import Su2Quartic.Read

/-! Exact removal and restoration of a quadratic factor, including every degree above four. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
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

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


theorem factor_product (A B : Op n) (i : Slot n) :
    (1 + Joint.term A i) * (1 + Joint.term B i) = 1 + Joint.term (A + B) i := by
  have ht : Joint.term A i * Joint.term B i = 0 := by
    rw [Joint.term,Joint.term,smul_mul_assoc,mul_smul_comm,← mul_assoc,
      mul_assoc _ (gen (A i)),gen_swap (A i),mul_neg,← mul_assoc,gen_twice,
      zero_mul,neg_zero,zero_mul,smul_zero,smul_zero]
  have hadd : Joint.term (A+B) i = Joint.term A i + Joint.term B i := by
    rw [Joint.term,Joint.term,Joint.term,show (A+B) i = A i + B i from rfl,
      show gen (A i + B i) = gen (A i) + gen (B i) from map_add _ _ _,mul_add,smul_add]
  rw [hadd,add_mul,one_mul,mul_add,mul_one,ht]
  abel

theorem factors_product (A B : Op n) (L : List (Slot n)) :
    factors A L * factors B L = factors (A+B) L := by
  have hc (A : Op n) (i : Slot n) (p : Bra (Slot n)) :
      p * (1 + Joint.term A i) = (1 + Joint.term A i) * p := by
    rw [mul_add,add_mul,mul_one,one_mul,term_central]
  induction L with
  | nil => simp [factors]
  | cons i L ih =>
    have h (D : Op n) : factors D (i::L) = (1 + Joint.term D i) * factors D L := by simp [factors]
    rw [h,h,h,mul_assoc,← mul_assoc (factors A L),hc,mul_assoc _ (factors A L),
      ih,← mul_assoc,factor_product]

theorem remove_quadratic (A B : Op n) :
    Joint.weight (-B) * Joint.weight A = Joint.weight (A-B) := by
  rw [sub_eq_add_neg,add_comm]
  exact factors_product _ _ _

theorem restore_quadratic (A B : Op n) :
    Joint.weight B * Joint.weight (A-B) = Joint.weight A := by
  rw [show Joint.weight B * Joint.weight (A-B) = Joint.weight (B+(A-B))
    from factors_product _ _ _,add_sub_cancel]

end XuGap.Su2Construction.Quartic
end
