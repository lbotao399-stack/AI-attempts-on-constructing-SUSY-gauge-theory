import XuGap.MarkedCoordinates
import XuGap.PencilKernel
import XuGap.FourDifference

/-!
# Exact saturation for the centered pair

A nonzero centered coefficient forces four plus zero modes, without
a topological assumption on the link field. In the other direction
the four slots must read the entire kernel. Neither implication uses
a reduced determinant as extra input.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)} {p q : MajoranaPairs n}

theorem chargedOverlap.one_mark_zero (h : chargedOverlap D) (hn : Even n)
    (hd : 2 < finrank ℂ (LinearMap.ker D.mulVecLin)) (p : MajoranaPairs n) :
    singleRawPf D p = 0 := by
  obtain ⟨x,hx,hD,hm⟩ := oneBit_misses D p hd
  have he : (pairPencil D (pairBit p)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,(h.pencil_ker (oneBit_projector p) x).mpr ⟨hD,hm⟩⟩
  have hz := dressedPf_square hn h.charge (pairStretch p 0)
  rw [pairStretch_loss, zero_pow (by decide : 2 ≠ 0), sub_zero, one_smul, he] at hz
  exact sq_eq_zero_iff.mp hz

theorem chargedOverlap.no_vacuum (h : chargedOverlap D) (hn : Even n)
    (hd : 2 < finrank ℂ (LinearMap.ker D.mulVecLin)) :
    chargePf D = 0 := by
  obtain ⟨x,hx,hD,_⟩ := oneBit_misses D (0 : MajoranaPairs n) hd
  exact sq_eq_zero_iff.mp ((chargePf_square hn h.charge).trans
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,hD⟩))

theorem chargedOverlap.centered_eq_raw (h : chargedOverlap D) (hn : Even n)
    (hd : 2 < finrank ℂ (LinearMap.ker D.mulVecLin)) (p q : MajoranaPairs n) :
    centeredPairPf D p q = doubleRawPf D p q := by
  rw [centeredPairPf, h.one_mark_zero hn hd, h.one_mark_zero hn hd, h.no_vacuum hn hd]
  simp

theorem chargedOverlap.raw_square (h : chargedOverlap D) (hn : Even n) (hp : p ≠ q) :
    doubleRawPf D p q ^ 2 = (pairPencil D (pairBit p + pairBit q)).det := by
  have hs := bothStretch_loss hp (le_refl (1:ℝ))
  simp only [bothStretch, sub_self, Real.sqrt_zero, one_smul] at hs
  rw [doubleRawPf, dressedPf_square hn h.charge, hs]

theorem chargedOverlap.raw_regular (h : chargedOverlap D) (hn : Even n) (hp : p ≠ q) :
    doubleRawPf D p q ≠ 0 ↔ (pairPencil D (pairBit p + pairBit q)).det ≠ 0 := by
  rw [← h.raw_square hn hp]
  simp

theorem chargedOverlap.raw_reads (h : chargedOverlap D) (hn : Even n) (hp : p ≠ q) :
    doubleRawPf D p q ≠ 0 ↔
      ∀ x, D *ᵥ x = 0 → (∀ k, x (markedPairSlots p q k) = 0) → x = 0 := by
  rw [h.raw_regular hn hp, h.pencil_regular (twoBits_projector hp)]
  simp only [twoBits_zero _ hp]

theorem chargedOverlap.pair_four (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) (hc : centeredPairPf D p q ≠ 0) :
    finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧
    (∀ x, D *ᵥ x = 0 → spinGrade n *ᵥ x = x) ∧
    (∀ x, D *ᵥ x = 0 → (∀ k, x (markedPairSlots p q k) = 0) → x = 0) := by
  obtain ⟨hd,hl,_,he⟩ := h.centered_selection hn hp hc
  have hv : chargePf D = 0 := sq_eq_zero_iff.mp ((chargePf_square hn h.charge).trans hd)
  have hh : centeredPairPf D p q = doubleRawPf D p q := by
    rw [linearPairPf, hv, mul_zero, sub_zero] at hl
    rw [centeredPairPf, hv, add_zero, sub_sub, hl, sub_zero]
  rw [hh] at hc
  have hr := (h.raw_regular hn hp.1).mp hc
  have hm := (pairBit_plus hp.2.1).add (pairBit_plus hp.2.2)
  exact ⟨hm.four_kernel h.gw hr he,fun _ hx => (hm.chiral_kernel h.gw hr hx).1,
    (h.raw_reads hn hp.1).mp hc⟩

theorem chargedOverlap.saturation_iff (h : chargedOverlap D) (hn : Even n)
    (hp : validPlusPair p q) :
    0 < (centeredPairPf D p q).re ↔
    finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧
    (∀ x, D *ᵥ x = 0 → (∀ k, x (markedPairSlots p q k) = 0) → x = 0) := by
  constructor
  · intro hc
    have he := h.pair_four hn hp (by intro hz; rw [hz, Complex.zero_re] at hc; exact lt_irrefl _ hc)
    exact ⟨he.1,he.2.2⟩
  · rintro ⟨hd,hx⟩
    apply (h.centered_selection hn hp ?_).2.2.1
    rw [h.centered_eq_raw hn (by omega), h.raw_reads hn hp.1]
    exact hx

end XuGap

#print axioms XuGap.chargedOverlap.one_mark_zero
#print axioms XuGap.chargedOverlap.no_vacuum
#print axioms XuGap.chargedOverlap.centered_eq_raw
#print axioms XuGap.chargedOverlap.raw_square
#print axioms XuGap.chargedOverlap.raw_regular
#print axioms XuGap.chargedOverlap.raw_reads
#print axioms XuGap.chargedOverlap.pair_four
#print axioms XuGap.chargedOverlap.saturation_iff
