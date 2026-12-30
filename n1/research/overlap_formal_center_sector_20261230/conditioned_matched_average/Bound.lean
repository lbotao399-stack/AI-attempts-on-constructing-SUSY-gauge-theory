import Tilt

namespace MatchEstimate

open MatchedTilt

def mag (x : Int) := if 0 ≤ x then x else -x

theorem magNonneg (x : Int) : 0 ≤ mag x := by
  unfold mag
  split <;> omega

theorem interval (x r : Int) : mag x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold mag
  split <;> omega

theorem productMag (x y : Int) : mag (x*y) = mag x * mag y := by
  by_cases hx : 0 ≤ x
  · rw [show mag x = x by simp [mag,hx]]
    by_cases hy : 0 ≤ y
    · simp [mag,hy,Int.mul_nonneg hx hy]
    · have h := Int.mul_le_mul_of_nonneg_left (show y ≤ 0 by omega) hx
      rw [Int.mul_zero] at h
      rw [show mag y = -y by simp [mag,hy], Int.mul_neg]
      unfold mag
      split <;> omega
  · have hn : 0 ≤ -x := by omega
    rw [show mag x = -x by simp [mag,hx]]
    by_cases hy : 0 ≤ y
    · have h := Int.mul_nonneg hn hy
      rw [Int.neg_mul] at h
      rw [show mag y = y by simp [mag,hy], Int.neg_mul]
      unfold mag
      split <;> omega
    · have h := Int.mul_nonneg hn (show 0 ≤ -y by omega)
      rw [Int.neg_mul_neg] at h
      rw [show mag y = -y by simp [mag,hy], Int.neg_mul_neg]
      simp [mag,h]

def projected (R t v u : Int) : Prop :=
  if t ≤ 0 then u = 0 else mag u ≤ R ∧ mag (v-t*u) = max 0 (mag v-R*t)

theorem stable (R d n t v u : Int) (hr : 0 ≤ R)
    (bound : mag n ≤ R*d) (h : projected R t v u) :
    mag (n-d*u) ≤ 2*(mag (n-v) + R*mag (d-t)) := by
  have he : d-t ≤ mag (d-t) := by unfold mag; split <;> omega
  have hd := Int.mul_le_mul_of_nonneg_left he hr
  rw [Int.mul_sub] at hd
  have he' := magNonneg (n-v)
  have hpos := Int.mul_nonneg hr (magNonneg (d-t))
  unfold projected at h
  split at h
  · subst u
    rw [Int.mul_zero,Int.sub_zero]
    have ht := Int.mul_le_mul_of_nonneg_left (show t ≤ 0 by omega) hr
    rw [Int.mul_zero] at ht
    omega
  · obtain ⟨hu,hv⟩ := h
    have hk := Int.mul_le_mul_of_nonneg_right hu (magNonneg (d-t))
    rw [← productMag,Int.mul_comm u,Int.sub_mul] at hk
    have ha : mag v ≤ mag n + mag (n-v) := by unfold mag; repeat' first | split | omega
    have hb : mag (n-d*u) ≤ mag (n-v)+mag (v-t*u)+mag (d*u-t*u) := by
      unfold mag
      repeat' first | split | omega
    omega

end MatchEstimate
