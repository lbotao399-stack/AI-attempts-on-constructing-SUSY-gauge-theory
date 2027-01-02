import Su2Schur.Saturation
import Su2Scalar.Subtraction

/-! Exact normalization follows from saturation, including the case of a zero coarse vacuum. -/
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


variable [NeZero l] (D : Op l) (J : Matrix (Slot n) (Slot l) ℂ)

/-- The original Gaussian divisor and the numerator in the original fine slot order. -/
def factor := (3:ℂ)⁻¹^(6*n^4) * pfaffianOrdered (slotCount l) (orderedMatrix (augmented D J))

variable [NeZero n]

theorem saturated_output (e : Even n) (hd : Dᵀ = -D) (f : Fin (slotCount n) → Test (Slot n)) :
    leftRead D J (blade f) = factor D J * ordered (reduced D J) (blade f) := by
  have h : leftRead D J (blade f) = rightRead D J (blade f) 1 := by
    change ordered D (pull J (1/3) (blade f)) = ordered D (pull J (1/3) (blade f) * 1)
    rw [mul_one]
  rw [h,top_schur D J hd,LinearMap.smul_apply,smul_eq_mul,on_unit,← Scalar.normalize_noise e,
    on_top _ (precision n),factor]
  have he : gaussian n 3 = ordered (precision n) := by
    rw [gaussian,Complex.ofReal_ofNat]
    rfl
  rw [he]
  ring

theorem output (e : Even n) (hd : Dᵀ = -D) (ha : IsUnit (augmented D J)) :
    leftRead D J = factor D J • ordered (reduced D J) := by
  have hs := berezin_equation _ (reduced_skew D J hd)
  refine Joint.unique _ _ _ (reduced_equation D J hd ha) ?_ (saturated_output D J e hd)
  intro i p
  rw [LinearMap.smul_apply,LinearMap.smul_apply,hs i,smul_neg]

end XuGap.Su2Construction.Schur
end
