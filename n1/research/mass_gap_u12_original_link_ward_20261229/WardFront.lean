import XuGap.ExteriorContact

/-!
# Left multiplication in the original test algebra
-/

noncomputable section
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {I : Type}

theorem front_anti (u v : Test I) (a : Bra I) :
    gen u * (gen v * a) = -(gen v * (gen u * a)) := by
  have h := raw_anti u v (1 : Bra I)
  simp only [raw_apply, one_mul] at h
  rw [← mul_assoc, ← mul_assoc, h, neg_mul]

#print axioms XuGap.Measured.front_anti

end XuGap.Measured
