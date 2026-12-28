import XuGap.PackedContractions
import XuGap.SingleShear

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Explicit opposite products on the physical labels

The factor for a positively paired coordinate is 1 − ηᵤηᵥ in
the contact and 1 + ηᵤηᵥ in the auxiliary polynomial.
-/

variable {n : ℕ} [NeZero n]

def localFactor (n : ℕ) [NeZero n] (r : ℕ) (t : ℂ) : Bra (Slot n) :=
  factorPair t (unitRow (labelAt n (r+r))) (unitRow (labelAt n (r+r+1)))

def direct (n : ℕ) [NeZero n] : ℕ → Bra (Slot n)
  | 0 => 1
  | r+1 => direct n r * localFactor n r 1

def inverse (n : ℕ) [NeZero n] : ℕ → Bra (Slot n)
  | 0 => 1
  | r+1 => localFactor n r (-1) * inverse n r

theorem direct_inverse (r : ℕ) : direct n r * inverse n r = 1 := by
  induction r with
  | zero => exact one_mul _
  | succ r ih =>
    rw [direct,inverse,mul_assoc,← mul_assoc (localFactor n r 1),localFactor,
      localFactor,factorPair_inv,one_mul,ih]

theorem inverse_direct (r : ℕ) : inverse n r * direct n r = 1 := by
  induction r with
  | zero => exact one_mul _
  | succ r ih =>
    rw [direct,inverse,mul_assoc,← mul_assoc (inverse n r),ih,one_mul,localFactor,localFactor]
    simpa only [neg_neg] using factorPair_inv (-1) (unitRow (labelAt n (r+r)))
      (unitRow (labelAt n (r+r+1)))

def contact (n : ℕ) [NeZero n] := direct n (slotCount n / 2)
def auxiliary (n : ℕ) [NeZero n] := inverse n (slotCount n / 2)

theorem contact_cancel : contact n * auxiliary n = 1 := direct_inverse _
theorem auxiliary_cancel : auxiliary n * contact n = 1 := inverse_direct _

#print axioms XuGap.OriginalMeasure.Occupied.direct_inverse
#print axioms XuGap.OriginalMeasure.Occupied.inverse_direct
#print axioms XuGap.OriginalMeasure.Occupied.contact_cancel
#print axioms XuGap.OriginalMeasure.Occupied.auxiliary_cancel

end XuGap.OriginalMeasure.Occupied
