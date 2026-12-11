import Mathlib.Algebra.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! Finite group algebra and overlap accounting only. Not Haar disintegration,
    Wilson concentration, the chessboard bound or physical D06. -/
namespace WilsonD06.InterfaceFrames154
section
variable {G : Type*} [Group G]
def align (a g b : G) : G := a⁻¹ * g * b

theorem tree_bond (a g b ae be : G) :
    align a g b * be * (align (a * ae) g (b * be))⁻¹ = ae := by
  unfold align
  group

theorem chord_alignment (a g b c d ae be : G) :
    align a g b * be * (align c g d)⁻¹ = ae ↔
      g * (b * be * d⁻¹) * g⁻¹ = a * ae * c⁻¹ := by
  unfold align
  constructor
  · intro h
    calc
      _ = a * ((a⁻¹ * g * b) * be * (c⁻¹ * g * d)⁻¹) * c⁻¹ := by group
      _ = _ := by rw [h]
  · intro h
    calc
      _ = a⁻¹ * (g * (b * be * d⁻¹) * g⁻¹) * c := by group
      _ = _ := by rw [h]; group

theorem hybrid_arc (hp hq bpath bedge aedge : G)
    (aligned : hp * bedge * hq⁻¹ = aedge) :
    hp * bpath * hq⁻¹ * aedge⁻¹ = hp * (bpath * bedge⁻¹) * hp⁻¹ := by
  rw [← aligned]
  group

theorem aligned_swap_involutive (hx hy a : G) :
    hx * (hx⁻¹ * a * hy) * hy⁻¹ = a := by group

theorem gauge_covariance (u v x y A B g : G) :
    align (u * A * x⁻¹) (u * g * v⁻¹) (v * B * y⁻¹) =
       x * align A g B * y⁻¹ := by unfold align; group

theorem exchange_root (a g b : G) : align b g⁻¹ a = (align a g b)⁻¹ := by
  unfold align
  group
end

theorem overlap_debit (D E l : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hl : 0 ≤ l) (hL : l ≤ 1) :
    (D+E)*l - |(D-E)*l| ≤ 2*min D E := by
  rw [abs_mul, abs_of_nonneg hl]
  rcases le_total D E with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hL)]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hL)]

#print axioms tree_bond
#print axioms chord_alignment
#print axioms hybrid_arc
#print axioms aligned_swap_involutive
#print axioms gauge_covariance
#print axioms exchange_root
#print axioms overlap_debit
end WilsonD06.InterfaceFrames154
