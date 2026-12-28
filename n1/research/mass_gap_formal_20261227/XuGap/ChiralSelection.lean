import XuGap.PairContacts
import XuGap.DyadicDegree

/-!
# Selection and sign of two centered plus insertions

The coefficients below still contain the vacuum contacts until the
finite difference is taken. The change of variables is made on the
undivided polynomial, including configurations of zero vacuum weight.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

structure chargedOverlap (D : CBlock (FullSlot n)) : Prop where
  charge : Dᵀ * chargeForm n = chargeForm n * D
  reality : respectsJ (spinReal n) D
  norm : ‖D-1‖ ≤ 1
  gw : obeysGW D

def validPlusPair (p q : MajoranaPairs n) : Prop := p ≠ q ∧ p.1.2 = 0 ∧ q.1.2 = 0

def chiralResponse (D : CBlock (FullSlot n)) (p q : MajoranaPairs n) (t : ℝ) : ℝ :=
  (dressedPf D (bothStretch p q t)).re

variable {p q : MajoranaPairs n}

theorem chiralResponse_quadratic (D : CBlock (FullSlot n)) (p q : MajoranaPairs n)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    chiralResponse D p q t =
      (chargePf D).re + t * (linearPairPf D p q).re + t^2 * (centeredPairPf D p q).re := by
  rw [chiralResponse, dressedPf_quadratic D p q ht.2, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    zero_mul, sub_zero]

theorem chargedOverlap.response_square (h : chargedOverlap D) (hn : Even n)
    (hp : p ≠ q) {t : ℝ} (ht : t ≤ 1) :
    (chiralResponse D p q t : ℂ)^2 = (pairPencil D (t • (pairBit p + pairBit q))).det := by
  rw [chiralResponse, dressedPf_real h.reality, dressedPf_square hn h.charge, bothStretch_loss hp ht]

theorem chargedOverlap.response_scale (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) :
    dyadicScale (chiralResponse D p q) (leftDilation n).det (rightDilation D).det := by
  intro t ht
  refine ⟨dressedPf_nonneg hn h.charge h.reality h.norm (bothStretch_bound p q ht),?_⟩
  have hm := ((pairBit_plus hp.2.1).add (pairBit_plus hp.2.2)).scale t
  rw [h.response_square hn hp.1 ht.2, h.response_square hn hp.1 (by linarith [ht.2]),
    pairPencil_det_half h.gw hm, smul_smul, show (1/2 : ℝ)*t = t/2 by ring]

theorem chargedOverlap.centered_nonneg (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) : 0 ≤ (centeredPairPf D p q).re := by
  rcases (h.response_scale hn hp).select (leftDilation_regular n)
    (chiralResponse_quadratic D p q) with h₁|h₂|h₃
  · exact le_of_eq h₁.2.2.symm
  · exact le_of_eq h₂.2.2.symm
  · exact h₃.2.2

theorem chargedOverlap.centered_real (h : chargedOverlap D) (p q : MajoranaPairs n) :
    ((centeredPairPf D p q).re : ℂ) = centeredPairPf D p q := by
  simp only [centeredPairPf, doubleRawPf, singleRawPf, Complex.add_re, Complex.sub_re,
    Complex.ofReal_add, Complex.ofReal_sub, dressedPf_real h.reality, chargePf_real h.reality]

theorem chargedOverlap.centered_selection (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) (hc : centeredPairPf D p q ≠ 0) :
    D.det = 0 ∧ linearPairPf D p q = 0 ∧ 0 < (centeredPairPf D p q).re ∧
      16 * (rightDilation D).det = (leftDilation n).det := by
  have hc' : (centeredPairPf D p q).re ≠ 0 := by
    intro he
    apply hc
    rw [← h.centered_real, he, Complex.ofReal_zero]
  obtain ⟨ha,hb,he⟩ := (h.response_scale hn hp).degree_two (leftDilation_regular n)
    (chiralResponse_quadratic D p q) hc'
  refine ⟨?_,?_,he⟩
  · rw [← chargePf_square hn h.charge, ← chargePf_real h.reality, ha]
    norm_num
  · have hh : ((linearPairPf D p q).re : ℂ) = linearPairPf D p q := by
      simp only [linearPairPf, singleRawPf, two_mul, Complex.add_re, Complex.sub_re,
        Complex.ofReal_add, Complex.ofReal_sub, dressedPf_real h.reality, chargePf_real h.reality]
    rw [← hh, hb, Complex.ofReal_zero]

theorem chargedOverlap.centered_regular (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) (hd : D.det ≠ 0) : centeredPairPf D p q = 0 :=
  Classical.byContradiction fun he => hd (h.centered_selection hn hp he).1

end XuGap

#print axioms XuGap.chiralResponse_quadratic
#print axioms XuGap.chargedOverlap.response_square
#print axioms XuGap.chargedOverlap.response_scale
#print axioms XuGap.chargedOverlap.centered_nonneg
#print axioms XuGap.chargedOverlap.centered_real
#print axioms XuGap.chargedOverlap.centered_selection
#print axioms XuGap.chargedOverlap.centered_regular
