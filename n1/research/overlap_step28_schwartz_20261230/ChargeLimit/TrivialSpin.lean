import ChargeLimit.FixedSpin

/-! Translation invariants are Poincaré invariants in finite rank. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Vacua
open Physical Frames
variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]

lemma lower_fixed (z : ℂ) (x : Fixed W) : T.poincare 0 (lower z) x = x := by
  apply (T.poincare 0 Pauli.swap).injective
  rw [← spin_mul W,lower_swap,spin_mul W]
  exact shear_fixed W (-z) ⟨_,spin_fixed W Pauli.swap x⟩

lemma trivial_spin (A : Spin) (x : Fixed W) : T.poincare 0 A x = x := by
  have h (B : Spin) (hb : B.val 1 0 ≠ 0) : T.poincare 0 B x = x := by
    rw [three_shears B hb,spin_mul W,spin_mul W,shear_fixed W,lower_fixed W,shear_fixed W]
  by_cases ha : A.val 1 0 = 0
  · have h' := h _ (lower_nonzero A ha)
    rw [spin_mul W] at h'
    exact (lower_fixed W 1 ⟨_,spin_fixed W A x⟩).symm.trans h'
  exact h A ha

theorem invariant (a : X) (A : Spin) (x : Fixed W) : T.poincare a A x = x := by
  have h := W.poincare_mul a 0 1 A
  simp only [WithLp.ofLp_zero,mulVec_zero,WithLp.toLp_zero,add_zero,one_mul] at h
  rw [h]
  change T.poincare a 1 (T.poincare 0 A x) = _
  rw [trivial_spin W]
  exact x.property a

end ChargeLimit.Vacua
