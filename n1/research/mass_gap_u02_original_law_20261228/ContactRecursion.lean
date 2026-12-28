import XuGap.AuxiliaryPair
import XuGap.ContactSource

/-!
# The contact transformation as an exact triangular recurrence

Make a single change to the final auxiliary row. The other terms
have two fewer rows. This fixes the sign also when sources coincide.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalJoint_last (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (B F : Matrix (Fin k) r.slots ℂ) (u w g f : r.slots → ℂ) :
    originalJoint r U (appendedRows B u w) (appendedRows F g f) =
      originalJoint r U (appendedRows B u w) (appendedRows F g 0) -
        originalJoint r U B F * (g ⬝ᵥ (charge *ᵥ f)) +
        ∑ j, (F j ⬝ᵥ (charge *ᵥ f)) * originalJoint r U (B.updateRow j u) (F.updateRow j g) := by
  by_cases h : originalActive r U
  · let o := jointOrder (slotOrder r.geometry.n)
    let A := jointForm (actualU1Form r U) (-charge)
    have hn : 0 < slotCount r.geometry.n + slotCount r.geometry.n := by
      have := slotCount_pos r.geometry.n
      omega
    have ha : Aᵀ = -A := jointForm_skew (actualU1Form_skew r U h)
      (by rw [transpose_neg,original_charge_skew])
    have hw : Sum.elim w f = Sum.elim w (0 : r.slots → ℂ) +
        (auxiliaryVector f ᵥ* A) := by
      unfold A
      rw [auxiliary_equation]
      funext j
      cases j <;> simp
    have hf (j : Fin k) :
        (jointRows B F *ᵥ auxiliaryVector f) j = -(F j ⬝ᵥ (charge *ᵥ f)) :=
      auxiliary_contact (B j) (F j) f
    simp only [originalJoint,jointWord,jointRows_two]
    rw [hw,auxiliary_split o hn A,slotWord_shear o hn A ha,auxiliary_contact]
    simp only [hf,jointRows_change,neg_mul,Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add,
      mul_add,mul_neg,← mul_assoc]
    simp_rw [Finset.mul_sum]
    rw [← add_assoc,← sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold originalActive at h
  simp [originalJoint,not_ne_iff.mp h]

end XuGap

#print axioms XuGap.originalJoint_last
