import XuGap.SiteSaturation

/-!
# Separated real plus profiles

The profiles are arbitrary nonnegative finite site weights with
disjoint supports. They include any common positive normalization
at the fine cutoff. The coefficient is kept undivided.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ}

structure plusTests (f g : BoxSite n → ℝ) : Prop where
  left : ∀ x, 0 ≤ f x
  right : ∀ x, 0 ≤ g x
  apart : ∀ x, f x * g x = 0

variable [NeZero n] {D : CBlock (FullSlot n)} {f g : BoxSite n → ℝ}

def plusPairValue (D : CBlock (FullSlot n)) (f g : BoxSite n → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * g y * (sitePairPf D x y).re

def markedKernel (D : CBlock (FullSlot n)) (f g : BoxSite n → ℝ) : Prop :=
  finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧
    ∃ x y, 0 < f x ∧ 0 < g y ∧ readsPair D x y

theorem plusPair_continuous (f g : BoxSite n → ℝ) :
    Continuous (fun D : CBlock (FullSlot n) => plusPairValue D f g) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (Complex.continuous_re.comp (sitePair_continuous _ _))

theorem chargedOverlap.plusPair_complex (h : chargedOverlap D) (f g : BoxSite n → ℝ) :
    (plusPairValue D f g : ℂ) =
      ∑ x, ∑ y, (f x : ℂ) * (g y : ℂ) * sitePairPf D x y := by
  simp only [plusPairValue, Complex.ofReal_sum, Complex.ofReal_mul, h.sitePair_real]

theorem chargedOverlap.term_nonneg (h : chargedOverlap D) (hn : Even n)
    (hf : plusTests f g) (x y : BoxSite n) :
    0 ≤ f x * g y * (sitePairPf D x y).re := by
  by_cases hxy : x = y
  · rw [hxy, hf.apart, zero_mul]
  exact mul_nonneg (mul_nonneg (hf.left x) (hf.right y)) (h.sitePair_nonneg hn hxy)

theorem chargedOverlap.plusPair_nonneg (h : chargedOverlap D) (hn : Even n)
    (hf : plusTests f g) : 0 ≤ plusPairValue D f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h.term_nonneg hn hf x y

theorem chargedOverlap.plusPair_iff (h : chargedOverlap D) (hn : Even n)
    (hf : plusTests f g) : 0 < plusPairValue D f g ↔ markedKernel D f g := by
  constructor
  · intro hpos
    unfold plusPairValue at hpos
    obtain ⟨x,hx⟩ := positiveSummand hpos
    obtain ⟨y,hy⟩ := positiveSummand hx
    have hs := pos_of_mul_pos_right hy (mul_nonneg (hf.left _) (hf.right _))
    have hw := pos_of_mul_pos_left hy hs.le
    have hxy : x ≠ y := by
      intro he
      subst y
      exact hw.ne' (hf.apart _)
    obtain ⟨hk,hr⟩ := (h.sitePair_iff hn hxy).mp hs
    exact ⟨hk,x,y,pos_of_mul_pos_left hw (hf.right _),pos_of_mul_pos_right hw (hf.left _),hr⟩
  · rintro ⟨hk,x,y,hx,hy,hr⟩
    have hxy : x ≠ y := by
      intro he
      subst y
      exact (mul_pos hx hy).ne' (hf.apart _)
    have hs := (h.sitePair_iff hn hxy).mpr ⟨hk,hr⟩
    have he := mul_pos (mul_pos hx hy) hs
    exact (he.trans_le (Finset.single_le_sum
      (f := fun a => f x * g a * (sitePairPf D x a).re)
      (fun a _ => h.term_nonneg hn hf x a) (Finset.mem_univ y))).trans_le
      (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun a _ => h.term_nonneg hn hf b a)
        (Finset.mem_univ x))

theorem chargedOverlap.profile_pure (h : chargedOverlap D) (hn : Even n)
    (hf : plusTests f g) (hk : markedKernel D f g) :
    ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v := by
  obtain ⟨hd,x,y,hx,hy,hr⟩ := hk
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (mul_pos hx hy).ne' (hf.apart _)
  exact h.sitePair_pure hn hxy ((h.sitePair_iff hn hxy).mpr ⟨hd,hr⟩)

theorem chargedOverlap.plusPair_regular (h : chargedOverlap D) (hn : Even n)
    (hf : plusTests f g) (hd : D.det ≠ 0) : plusPairValue D f g = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hxy : x = y
  · rw [hxy, hf.apart, zero_mul]
  rw [h.sitePair_regular hn hxy hd, Complex.zero_re, mul_zero]

end XuGap

#print axioms XuGap.plusPair_continuous
#print axioms XuGap.chargedOverlap.plusPair_complex
#print axioms XuGap.chargedOverlap.term_nonneg
#print axioms XuGap.chargedOverlap.plusPair_nonneg
#print axioms XuGap.chargedOverlap.plusPair_iff
#print axioms XuGap.chargedOverlap.profile_pure
#print axioms XuGap.chargedOverlap.plusPair_regular
