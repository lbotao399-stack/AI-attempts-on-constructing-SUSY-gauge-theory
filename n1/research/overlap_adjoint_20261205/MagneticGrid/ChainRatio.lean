import Mathlib

/-!
# One-dimensional oscillator with a single excluded row
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Real
def clipped (x : ℝ) := max (-(1/2)) (min (1/2) x)
def ratio (x : ℝ) := 1 - clipped x

theorem clipped_eq {x : ℝ} (a : -(1/2) ≤ x) (b : x ≤ 1/2) : clipped x = x := by
  rw [clipped,min_eq_right b,max_eq_right a]

theorem ratio_pos (x : ℝ) : 0 ≤ ratio x := by
  have h : clipped x ≤ 1/2 := max_le (by norm_num) (min_le_left _ _)
  unfold ratio
  linarith

theorem ratio_le (x : ℝ) : ratio x ≤ 3/2 := by
  have h : -(1/2) ≤ clipped x := le_max_left _ _
  unfold ratio
  linarith

theorem ratio_floor {h : ℝ} (hp : 0 ≤ h) (hs : h ≤ 1/16) (x : ℝ) :
    h ≤ 1 + ratio x ^ 2 - ratio x - ratio (x+h) := by
  have mono : ratio (x+h) ≤ ratio x := sub_le_sub_left
    (max_le_max le_rfl (min_le_min le_rfl (by linarith : x ≤ x+h))) 1
  rcases le_or_gt x (-(1/4)) with a|a
  · have ha : clipped x ≤ -(1/4) := max_le (by norm_num)
      ((min_le_right _ _).trans a)
    unfold ratio at *
    nlinarith [sq_nonneg (clipped x+1/4)]
  rcases le_or_gt (1/4) x with b|b
  · have hb : 1/4 ≤ clipped x := (le_min (by norm_num) b).trans (le_max_right _ _)
    unfold ratio at *
    nlinarith [sq_nonneg (clipped x-1/4)]
  unfold ratio
  rw [clipped_eq (x := x) (by linarith) (by linarith),
    clipped_eq (x := x+h) (by linarith) (by linarith)]
  nlinarith [sq_nonneg x]

theorem clip_sine (x : ℝ) : |clipped x - sin x| ≤ 8*x^2 := by
  by_cases h : |x| ≤ 1/2
  · rw [clipped_eq (abs_le.mp h).1 (abs_le.mp h).2,abs_sub_comm]
    have t := Real.sin_bound (x := x) (by linarith)
    have q : |x|^4 ≤ |x|^2 := pow_le_pow_of_le_one (abs_nonneg x) (by linarith) (by decide)
    have b : |x|^3 ≤ |x|^2 := pow_le_pow_of_le_one (abs_nonneg x) (by linarith) (by decide)
    have c : |x^3| ≤ x^2 := by rw [abs_pow]; simpa only [sq_abs] using b
    rw [sq_abs] at q
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2,
      (abs_le.mp c).1,(abs_le.mp c).2,sq_nonneg x]
  have k : 1/4 ≤ x^2 := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (not_le.mp h).le 2
    rw [sq_abs] at u
    linarith
  have a := ratio_pos x
  have b := ratio_le x
  unfold ratio at a b
  exact abs_le.mpr ⟨by linarith [Real.sin_le_one x],by linarith [Real.neg_one_le_sin x]⟩

variable {L : ℕ} [NeZero L]

def lastIndex (L : ℕ) := ((L/2 : ℕ) : ZMod L)
def angle (j : ZMod L) : ℝ := 2 * Real.pi * (j.valMinAbs : ℝ) / L

theorem last_value (L : ℕ) [NeZero L] : (lastIndex L).valMinAbs = (L/2 : ℕ) := by
  rw [ZMod.valMinAbs_spec]
  have p : 0 < L := NeZero.pos L
  exact ⟨by rw [Int.cast_natCast]; rfl,by constructor <;> omega⟩

theorem next_angle {j : ZMod L} (h : j ≠ lastIndex L) :
    angle (j+1) = angle j + 2*Real.pi/L := by
  have a := ZMod.valMinAbs_mem_Ioc j
  have ne : j.valMinAbs ≠ (L/2 : ℕ) := by
    intro e
    apply h
    have he := ((ZMod.valMinAbs_spec _ _).mp e).1
    rw [Int.cast_natCast] at he
    exact he
  have b : (j+1).valMinAbs = j.valMinAbs+1 := by
    rw [ZMod.valMinAbs_spec]
    obtain ⟨p,q⟩ := a
    exact ⟨by simp,by constructor <;> omega⟩
  unfold angle
  rw [b,Int.cast_add,Int.cast_one,←add_div]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.clipped_eq
#print axioms XuGap.MagneticGrid.ratio_pos
#print axioms XuGap.MagneticGrid.ratio_le
#print axioms XuGap.MagneticGrid.ratio_floor
#print axioms XuGap.MagneticGrid.clip_sine
#print axioms XuGap.MagneticGrid.last_value
#print axioms XuGap.MagneticGrid.next_angle
