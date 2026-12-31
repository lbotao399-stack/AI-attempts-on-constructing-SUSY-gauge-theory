import ActualOriginalE2FieldOrderContact
import XuGap.ContactTransport
import XuGap.LeftDeletion

/-! Exact native contact shear conversion in FIELD order.
The original contact_shear uses right raw multiplication and
right remove. The two minus signs from prepend and parity_remove
are essential. Since the actual contact source is a product of
physical pair factors, its action commutes with parity. This
binds L_i=c_i−leftErase N_i to actual ordinary physical λ_i
insertion, not a free centered operator convention. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldLocalContactParity (r:ℕ)(F:Bra (Slot n)):
    parity (sourceAction (localFactor n r 1) F)=
      sourceAction (localFactor n r 1) (parity F):=by
  unfold localFactor
  rw [act_pair,act_pair,map_sub,map_smul,parity_remove,parity_remove,
    map_neg,neg_neg]

theorem actualOldDirectContactParity (r:ℕ)(F:Bra (Slot n)):
    parity (sourceAction (direct n r) F)=sourceAction (direct n r) (parity F):=by
  induction r generalizing F with
  | zero=>simp [direct]
  | succ r ih=>
    rw [direct,map_mul,Module.End.mul_apply,Module.End.mul_apply,
      ih,actualOldLocalContactParity]

theorem actualOldContactParity (F:Bra (Slot n)):
    parity (sourceAction (contact n) F)=sourceAction (contact n) (parity F):=
  actualOldDirectContactParity _ F

theorem actualOldContactLeftErase (z:Test (Slot n))(F:Bra (Slot n)):
    sourceAction (contact n) (leftErase z F)=
      leftErase z (sourceAction (contact n) F):=by
  simp only [leftErase,LinearMap.comp_apply]
  rw [←actualOldContactParity,contact_shear.contract]

theorem actualOldAxisChargeRow (i:Slot n):axis i ᵥ* charge=charge i:=by
  funext j
  simp [Matrix.vecMul,axis,Pi.single_apply]

/-- The contact moves through actual LEFT multiplication as
S c_i=(c_i+leftErase N_i)S, not the formula for raw right
multiplication. N_i=-charge_i. -/
theorem actualOldContactLeftGen (i:Slot n)(F:Bra (Slot n)):
    sourceAction (contact n) (gen (axis i)*F)=
      gen (axis i)*sourceAction (contact n) F+
        leftErase (actualFieldOrderN n i) (sourceAction (contact n) F):=by
  rw [prepend,contact_shear.field,←actualOldContactParity,←prepend,
    actualOldAxisChargeRow]
  have h:=parity_remove (charge i) (sourceAction (contact n) F)
  change leftErase (charge i) (sourceAction (contact n) F)=
    -remove (charge i) (parity (sourceAction (contact n) F)) at h
  have hn:actualFieldOrderN n i= -(charge i):=rfl
  rw [hn,erase_neg,h,neg_neg]

/-- Hence the actual raw ordinary λ insertion in a centered
field-order follower is exactly L_i=c_i−N_i d. -/
theorem actualOldRawLetterShear (i:Slot n)(F:Bra (Slot n)):
    sourceAction (contact n) (actualFieldOrderRawLetter i F)=
      gen (axis i)*sourceAction (contact n) F:=by
  unfold actualFieldOrderRawLetter
  rw [map_sub,actualOldContactLeftGen,actualOldContactLeftErase,add_sub_cancel_right]

theorem actualOldRawPairShear (j k:Slot n)(F:Bra (Slot n)):
    sourceAction (contact n) (actualFieldOrderRawLetter j
      (actualFieldOrderRawLetter k F))=
      gen (axis j)*gen (axis k)*sourceAction (contact n) F:=by
  rw [actualOldRawLetterShear,actualOldRawLetterShear,mul_assoc]

/-- Actual literal centeredField read of the raw-pair insertion
is the original ordinary Gaussian read on the same contact
transformed follower, with the exact same U. -/
theorem actualOldRawPairFieldRead (U:Config n)(j k:Slot n)(F:Bra (Slot n)):
    centeredField U (actualFieldOrderRawLetter j
      (actualFieldOrderRawLetter k F))=
      original U (gen (axis j)*gen (axis k)*sourceAction (contact n) F):=by
  unfold centeredField
  change original U (sourceAction (contact n)
    (actualFieldOrderRawLetter j (actualFieldOrderRawLetter k F)))=_
  rw [actualOldRawPairShear]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldRawPairFieldRead
