import XuGap.WardResolventRamp

/-!
# A positive two-mass quotient on a physical slot
-/

noncomputable section
namespace XuGap.WardAdaptive

def shifted (a v : ℝ) := a + v * (1-a)

def chord (a v : ℝ) := shifted a v ^ 2 / shifted a (2*v)

def square (a v : ℝ) := a^2 + v^2

def slice (a v : ℝ) := v^2 / square a v

variable {a v : ℝ}

theorem shifted_pos (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) : 0 < shifted a v := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simpa [shifted] using hv
  exact add_pos_of_pos_of_nonneg h (mul_nonneg hv.le (sub_nonneg.mpr hu))

theorem chord_pos (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) : 0 < chord a v :=
  div_pos (pow_pos (shifted_pos ha hu hv) _) (shifted_pos ha hu (by positivity))

theorem chord_inc (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) :
    (chord a v - a) * shifted a (2*v) = (v*(1-a))^2 := by
  rw [sub_mul,chord, div_mul_cancel₀ _ (shifted_pos ha hu (by positivity)).ne']
  unfold shifted
  ring

theorem chord_base (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) : a ≤ chord a v := by
  have h : 0 * shifted a (2*v) ≤ (chord a v - a) * shifted a (2*v) := by
    rw [zero_mul,chord_inc ha hu hv]
    exact sq_nonneg _
  exact sub_nonneg.mp (le_of_mul_le_mul_right h (shifted_pos ha hu (by positivity)))

theorem chord_half (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) (hs : 2*v ≤ 1) :
    a+v ≤ 2*chord a v := by
  have hd : 0 ≤ 1-2*v := by linarith
  rw [chord, ← mul_div_assoc, le_div_iff₀ (shifted_pos ha hu (by positivity))]
  unfold shifted
  have h : 0 ≤ a * (a * (1-2*v+2*v^2) + v*(1-2*v)) := by positivity
  linarith only [h]

theorem chord_cap (ha : 0 ≤ a) (hu : a ≤ 1) (hv : 0 < v) :
    chord a v ^ 2 ≤ a^2 + 2*v^2 := by
  have h : shifted a v ≤ shifted a (2*v) := by
    unfold shifted
    nlinarith
  have he : chord a v ≤ shifted a (2*v) := by
    rw [chord,div_le_iff₀ (shifted_pos ha hu (by positivity)),← sq]
    exact pow_le_pow_left₀ (shifted_pos ha hu hv).le h _
  have ht : chord a v + a ≤ 2 * shifted a (2*v) := by linarith [chord_base ha hu hv]
  have hi := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (chord_base ha hu hv))
  have hj : v*(1-a) ≤ v := mul_le_of_le_one_right hv.le (by linarith)
  have hk := pow_le_pow_left₀ (mul_nonneg hv.le (sub_nonneg.mpr hu)) hj 2
  linarith only [hi, hk, chord_inc ha hu hv]

#print axioms XuGap.WardAdaptive.shifted
#print axioms XuGap.WardAdaptive.chord
#print axioms XuGap.WardAdaptive.square
#print axioms XuGap.WardAdaptive.slice
#print axioms XuGap.WardAdaptive.shifted_pos
#print axioms XuGap.WardAdaptive.chord_pos
#print axioms XuGap.WardAdaptive.chord_inc
#print axioms XuGap.WardAdaptive.chord_base
#print axioms XuGap.WardAdaptive.chord_half
#print axioms XuGap.WardAdaptive.chord_cap

end XuGap.WardAdaptive
