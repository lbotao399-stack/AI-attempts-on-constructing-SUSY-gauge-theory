import XuGap.OverlapDetBound

/-!
# Filling the pure plus kernel without changing the other modes

All matrices act on the original full slots. The projection is required
to fix the entire kernel. Its orthogonality and support supply the
left nullspace relation by grade hermiticity.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

structure plusKernel (D K : CBlock (FullSlot n)) : Prop where
  self : star K = K
  plus : spinGrade n * K = K
  null : D * K = 0
  fixes : ∀ v, D *ᵥ v = 0 → K *ᵥ v = v

theorem plusKernel.right (k : plusKernel D K) : K * spinGrade n = K := by
  simpa only [Matrix.star_mul, k.self, spinGrade_star] using congrArg star k.plus

theorem plusKernel.left_null (k : plusKernel D K) (h : chargedOverlap D) : K * D = 0 := by
  have hz : star D * K = 0 := by
    rw [← k.plus, ← mul_assoc, h.grade, mul_assoc, k.null, mul_zero]
  simpa only [Matrix.star_mul, k.self, star_star, star_zero] using congrArg star hz

theorem plusKernel.square (k : plusKernel D K) : K * K = K := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact k.fixes _ (by rw [mulVec_mulVec, k.null, zero_mulVec])

theorem plusKernel.regular (k : plusKernel D K) (h : chargedOverlap D) :
    (D + K).det ≠ 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,he⟩
  have hz : K *ᵥ v = 0 := by
    have he' := congrArg (fun w => K *ᵥ w) he
    change K *ᵥ (D + K) *ᵥ v = K *ᵥ 0 at he'
    rw [mulVec_mulVec, mul_add, k.left_null h, k.square, zero_add, mulVec_zero] at he'
    exact he'
  rw [add_mulVec, hz, add_zero] at he
  exact hv ((k.fixes v he).symm.trans hz)

theorem plusKernel.fill_gw (k : plusKernel D K) (h : chargedOverlap D) : obeysGW (D+K) := by
  have hh : D * spinGrade n * K = 0 := by rw [mul_assoc, k.plus, k.null]
  rw [obeysGW, add_mul, mul_add, add_mul, mul_add, hh, add_zero, k.right, k.plus, mul_add,
    k.left_null h, k.square, zero_add, smul_add, ← h.gw]
  module

theorem plusKernel.inverse (k : plusKernel D K) (h : chargedOverlap D) :
    (D+K) * (D+K)⁻¹ = 1 ∧ (D+K)⁻¹ * (D+K) = 1 :=
  ⟨mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (k.regular h)),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (k.regular h))⟩

theorem plusKernel.complement (k : plusKernel D K) (h : chargedOverlap D) :
    D * (D+K)⁻¹ = 1 - K := by
  obtain ⟨ha,_⟩ := k.inverse h
  have hk : K * (D+K)⁻¹ = K := by
    have he : K * (D+K) = K := by rw [mul_add,k.left_null h,k.square,zero_add]
    conv_lhs => lhs; rw [← he]
    rw [mul_assoc,ha,mul_one]
  rw [add_mul,hk] at ha
  exact eq_sub_of_add_eq ha

end XuGap

#print axioms XuGap.plusKernel.right
#print axioms XuGap.plusKernel.left_null
#print axioms XuGap.plusKernel.square
#print axioms XuGap.plusKernel.regular
#print axioms XuGap.plusKernel.fill_gw
#print axioms XuGap.plusKernel.inverse
#print axioms XuGap.plusKernel.complement
