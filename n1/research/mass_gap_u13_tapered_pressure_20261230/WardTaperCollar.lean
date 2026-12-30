import XuGap.WardTaperTail

/-!
# Angular curvature in the volume-preserving spherical coordinates
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

variable {p T δ : ℝ}

theorem angular_margin (hp : 1/2 ≤ p) (h1 : p ≤ 1)
    (ht : p^2*(1+T^2) ≤ 1) (hδ : δ = 1-115200*(1-p)) (hd : 0 ≤ δ) :
    δ^2 ≤ p*(1-T^2) := by
  have hu : δ ≤ 1 := by linarith
  have hl : δ^2 ≤ 4*p-3 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < p by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ p by linarith),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h1)]

theorem angular_form (hp : 1/2 ≤ p) (h1 : p ≤ 1)
    (ht : p^2*(1+T^2) ≤ 1) (hδ : δ = 1-115200*(1-p)) (hd : 0 < δ)
    (v z y : ℝ) :
    v^2 ≤ p*(v^2 - 2*T*v*z + z^2 + y^2)/δ^2 := by
  rw [le_div_iff₀ (pow_pos hd _)]
  have hm := mul_le_mul_of_nonneg_left (angular_margin hp h1 ht hδ hd.le) (sq_nonneg v)
  have hp' : 0 ≤ p := by linarith
  nlinarith [mul_nonneg hp' (sq_nonneg (z-T*v)),mul_nonneg hp' (sq_nonneg y)]

theorem angular_split (s θ : ℝ) :
    57600*((s+θ/2)^2+(s-θ/2)^2) = 115200*s^2 + 28800*θ^2 := by ring

theorem angular_constant :
    (57598:ℝ)+1/115200 = 57600*(2*(1-1/115200)^2-1) := by norm_num

theorem angular_gain {V W L r t κ : ℝ} (ht : t ≤ 1)
    (h : κ*r^2 ≤ V-L)
    (g : W ≤ (1-t)*L + t*V - κ*t*(1-t)*r^2) :
    κ*(1-t^2)*r^2 ≤ V-W := by
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)]

#print axioms XuGap.WardTaper.angular_margin
#print axioms XuGap.WardTaper.angular_form
#print axioms XuGap.WardTaper.angular_split
#print axioms XuGap.WardTaper.angular_constant
#print axioms XuGap.WardTaper.angular_gain

end XuGap.WardTaper
