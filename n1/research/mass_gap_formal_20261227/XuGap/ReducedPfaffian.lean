import XuGap.ModeMinor

/-!
# The reduced Pfaffian with the original charge orientation

The filled matrix is again a charged overlap in the finite algebraic
sense. This fixes the sign on all nonzero modes at once.
-/

noncomputable section
open Matrix Module
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.complement_norm (k : plusKernel D K) : ‖1-K‖ ≤ 1 := by
  have ha : star (1-K) * (1-K) = 1-K := by
    rw [star_sub, star_one,k.self,mul_sub,mul_one,sub_mul,one_mul,k.square,sub_self,sub_zero]
  have he := CStarRing.norm_star_mul_self (x := 1-K)
  rw [ha] at he
  nlinarith

theorem plusKernel.filled (k : plusKernel D K) (h : chargedOverlap D) :
    chargedOverlap (D+K) where
  charge := by
    rw [transpose_add, add_mul, mul_add, h.charge]
    apply congrArg ((chargeForm n * D) + ·)
    have ht := (k.real h).transpose spinReal_unitary spinReal_bar
    rw [chargeForm,mul_neg,← mul_assoc, ht,k.self,mul_assoc,k.right,neg_mul,mul_assoc,k.plus]
  reality := h.reality.add (k.real h)
  norm := by
    have he : D+K-1 = (D-1)*(1-K) := by
      rw [mul_sub,mul_one,sub_mul,k.null,one_mul]
      abel
    rw [he]
    exact (norm_mul_le _ _).trans (mul_le_one₀ h.norm (norm_nonneg _) k.complement_norm)
  gw := k.fill_gw h

def reducedPf (D K : CBlock (FullSlot n)) : ℝ := (chargePf (D+K)).re

theorem plusKernel.reduced_square (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) : (reducedPf D K : ℂ)^2 = (D+K).det := by
  have hf := k.filled h
  rw [reducedPf,chargePf_real hf.reality, chargePf_square hn hf.charge]

theorem plusKernel.reduced_pos (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) : 0 < reducedPf D K := by
  have hf := k.filled h
  refine lt_of_le_of_ne (chargePf_nonneg hn hf.charge hf.reality hf.norm) ?_
  intro he
  have hz : reducedPf D K = 0 := he.symm
  apply k.regular h
  rw [← k.reduced_square h hn, hz]
  norm_num

theorem plusKernel.reduced_cap (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) : reducedPf D K ≤ 1 :=
  (k.filled h).pf_cap hn

theorem plusKernel.line_response (k : plusKernel D K) (h : chargedOverlap D)
    (hn : Even n) (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {p q : MajoranaPairs n} (hp : validPlusPair p q) :
    (centeredPairPf D p q).re = lineMinor K p q * reducedPf D K := by
  apply (sq_eq_sq₀ (h.centered_nonneg hn hp)
    (mul_nonneg (k.minor_nonneg h p q) (k.reduced_pos h hn).le)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, h.centered_real, k.two_gram h hn hd hp, k.minor_det h,
    Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,k.reduced_square h hn]

end XuGap

#print axioms XuGap.plusKernel.complement_norm
#print axioms XuGap.plusKernel.filled
#print axioms XuGap.plusKernel.reduced_square
#print axioms XuGap.plusKernel.reduced_pos
#print axioms XuGap.plusKernel.reduced_cap
#print axioms XuGap.plusKernel.line_response
