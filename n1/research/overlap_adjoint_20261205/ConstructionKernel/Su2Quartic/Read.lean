import Su2Schur.Output

/-! Ordered fourth exterior coefficient with the three signs fixed by the original left deletions. -/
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


/-- Take ordered left derivatives before the scalar projection. -/
def reading (n : ℕ) : List (Slot n) → Bra (Slot n) →ₗ[ℂ] ℂ
  | [] => (Block.empty n).toLinearMap
  | i::L => (reading n L).comp (contractLeft (coordinate i))

theorem reading_nil (p : Bra (Slot n)) : reading n [] p = Block.empty n p := rfl

theorem reading_cons (i : Slot n) (L : List (Slot n)) (p : Bra (Slot n)) :
    reading n (i::L) p = reading n L (contractLeft (coordinate i) p) := rfl

theorem empty_factors (A : Op n) (L : List (Slot n)) : Block.empty n (factors A L) = 1 := by
  induction L with
  | nil => simp [factors]
  | cons i L ih =>
    rw [show factors A (i::L) = (1 + Joint.term A i) * factors A L by simp [factors],
      map_mul,map_add,map_one,Joint.term,map_smul,map_mul,empty_letter,
      zero_mul,smul_zero,add_zero,ih,one_mul]

theorem read_empty (A : Op n) : reading n [] (Joint.weight A) = 1 :=
  empty_factors A _


theorem front (u : Test (Slot n)) (j : Slot n) (L : List (Slot n)) (p : Bra (Slot n)) :
    reading n (j::L) (gen u * p) =
      u j * reading n L p - reading n L (gen u * contractLeft (coordinate j) p) := by
  rw [reading_cons,coordinate_step,map_sub,map_smul,smul_eq_mul]

theorem one_front (u : Test (Slot n)) (j : Slot n) (p : Bra (Slot n)) :
    reading n [j] (gen u * p) = u j * reading n [] p := by
  rw [front,reading_nil,reading_nil,map_mul,empty_letter,zero_mul,sub_zero]

theorem weight_step {A : Op n} (ha : Aᵀ = -A) (i : Slot n) (L : List (Slot n)) :
    reading n (i::L) (Joint.weight A) = reading n L (gen (A i) * Joint.weight A) := by
  rw [reading_cons,delete_weight A ha]

theorem read_two {A : Op n} (ha : Aᵀ = -A) (i j : Slot n) :
    reading n [i,j] (Joint.weight A) = A i j := by
  rw [weight_step ha,one_front,read_empty,mul_one]

end XuGap.Su2Construction.Quartic
end
