import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace CurvedCenterFullNoise

theorem distinct_warning_pack (o a d n : ℕ)
    (ho : o ≤ n) (ha : a ≤ n) (hd : d ≤ 4*a) : 4*o+d ≤ 8*n := by omega

theorem bad_exponential (H v : ℝ) (hv : v ≤ H/16) :
    Real.exp (-H/8) * (Real.exp v - 1) ≤ Real.exp (-H/16) := by
  calc
    _ ≤ Real.exp (-H/8) * Real.exp v :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Real.exp_pos _).le
    _ = Real.exp (-H/8+v) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem good_hit (A b W t r θ : ℝ) (h : 8*A*b*W*t*r ≤ θ) :
    A*(2*(2*b*W*t*r)) ≤ θ/2 := by
  have he : 2*(A*(2*(2*b*W*t*r))) = 8*A*b*W*t*r := by ring
  linarith only [he,h]

theorem packet_fee (B H b r : ℝ) (hB : 0 ≤ B) (hr : 64*b*r ≤ H) :
    B*4*b*r ≤ B*H/16 := by
  have he : 4*b*r ≤ H/16 := by linarith only [hr]
  calc
    _ = B*(4*b*r) := by ring
    _ ≤ B*(H/16) := mul_le_mul_of_nonneg_left he hB
    _ = _ := by ring

theorem relative_frame_slack (δ η e : ℝ)
    (hd : 0<δ) (hη : η ≤ (320/65536)*δ) (he : e ≤ δ/65536) :
    12*η+3*e < δ/16 := by linarith only [hd,hη,he]

theorem positive_lift_slack (δ d : ℝ) (hδ : δ ≤ 1) (hd : d < δ/16) :
    1/8+d < 3/16 := by linarith

theorem combined_margin (a b c d θ : ℝ)
    (ha:a≤θ) (hb:b≤θ) (hc:c≤θ) (hd:d≤θ) : a+b+c+d≤4*θ := by linarith

#print axioms distinct_warning_pack
#print axioms bad_exponential
#print axioms good_hit
#print axioms packet_fee
#print axioms relative_frame_slack
#print axioms positive_lift_slack
#print axioms combined_margin
end CurvedCenterFullNoise
