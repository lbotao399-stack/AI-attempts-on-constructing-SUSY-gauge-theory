import XuGap.QuartetDensity

/-!
# Exact support, normalization and contact-free bounds at every rank
-/

noncomputable section
open Matrix Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem chargedOverlap.mark_off (h : chargedOverlap D) (hn : Even n)
    (hd : ¬pureQuartet D) (x y : BoxSite n) : twoSiteMark D x y = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  unfold distinctMark
  split
  · rfl
  next he =>
    have hz : centeredPairPf D (plusLabel x a) (plusLabel y b) = 0 := by
      by_contra hc
      have hp := h.pair_four hn ⟨he,rfl,rfl⟩ hc
      exact hd ⟨hp.1,hp.2.1⟩
    rw [hz,Complex.zero_re]

theorem chargedOverlap.profile_off (h : chargedOverlap D) (hn : Even n)
    (hd : ¬pureQuartet D) {f g : BoxSite n → ℝ} (hf : plusTests f g) :
    plusPairValue D f g = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases he : x = y
  · rw [he, hf.apart, zero_mul]
  rw [← twoSiteMark_apart D he,h.mark_off hn hd,mul_zero]

theorem chargedOverlap.four_off (h : chargedOverlap D) (hn : Even n)
    (hd : ¬pureQuartet D) : fourDensity D = 0 := by
  simp [fourDensity, h.mark_off hn hd]

theorem chargedOverlap.four_iff (h : chargedOverlap D) (hn : Even n) :
    0 < fourDensity D ↔ pureQuartet D := by
  constructor
  · intro ha
    by_contra hd
    exact ha.ne' (h.four_off hn hd)
  · intro hd
    obtain ⟨K,k⟩ := hd.projection
    rw [k.density_eq h hn hd.1]
    exact k.reduced_pos h hn

theorem chargedOverlap.four_unit (h : chargedOverlap D) (hn : Even n) :
    0 ≤ fourDensity D ∧ fourDensity D ≤ 1 := by
  by_cases hd : pureQuartet D
  · obtain ⟨K,k⟩ := hd.projection
    rw [k.density_eq h hn hd.1]
    exact ⟨(k.reduced_pos h hn).le,k.reduced_cap h hn⟩
  rw [h.four_off hn hd]
  exact ⟨le_rfl,zero_le_one⟩

theorem chargedOverlap.two_site_nonneg (h : chargedOverlap D) (hn : Even n)
    (x y : BoxSite n) : 0 ≤ twoSiteMark D x y := by
  by_cases hd : pureQuartet D
  · obtain ⟨K,k⟩ := hd.projection
    rw [k.two_site h hn hd.1]
    exact mul_nonneg (k.site_minor_nonneg h x y) (k.reduced_pos h hn).le
  exact le_of_eq (h.mark_off hn hd x y).symm

end XuGap

#print axioms XuGap.chargedOverlap.mark_off
#print axioms XuGap.chargedOverlap.profile_off
#print axioms XuGap.chargedOverlap.four_off
#print axioms XuGap.chargedOverlap.four_iff
#print axioms XuGap.chargedOverlap.four_unit
#print axioms XuGap.chargedOverlap.two_site_nonneg
