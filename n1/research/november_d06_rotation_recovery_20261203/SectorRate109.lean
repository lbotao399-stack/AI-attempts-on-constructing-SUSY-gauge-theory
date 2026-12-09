import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite deterministic action geometry and error squeezing; not a construction
of the physical signed law, disintegration or asymptotic theorem. -/
namespace D06.SectorRate109
open Real

private theorem midpointCost (a b : ℝ) (ha : a ∈ Set.Icc 0 (π / 2))
    (hb : b ∈ Set.Icc 0 (π / 2)) :
    2*(1 - cos ((a+b)/2)) ≤ (1 - cos a) + (1 - cos b) := by
  have hp : 0 ≤ cos ((a+b)/2) := by
    apply cos_nonneg_of_mem_Icc
    exact ⟨by linarith [ha.1, hb.1, pi_pos], by linarith [ha.2,hb.2]⟩
  have h := mul_nonneg hp (sub_nonneg.mpr (cos_le_one ((a-b)/2)))
  have w := Real.cos_add_cos a b
  nlinarith

/-- Exact sharp four-arc convexity cost proved using trigonometric identities. -/
theorem fourArcCost (a b c d : ℝ) (ha : a ∈ Set.Icc 0 (π / 2))
    (hb : b ∈ Set.Icc 0 (π / 2))
    (hc : c ∈ Set.Icc 0 (π / 2)) (hd : d ∈ Set.Icc 0 (π / 2)) :
    4*(1-cos ((a+b+c+d)/4)) ≤
      (1-cos a)+(1-cos b)+(1-cos c)+(1-cos d) := by
  have hab : (a+b)/2 ∈ Set.Icc 0 (π/2) :=
    ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  have hcd : (c+d)/2 ∈ Set.Icc 0 (π/2) :=
    ⟨by linarith [hc.1,hd.1], by linarith [hc.2,hd.2]⟩
  have w := midpointCost _ _ hab hcd
  rw [show ((a+b)/2+(c+d)/2)/2=(a+b+c+d)/4 by ring] at w
  linarith [midpointCost a b ha hb, midpointCost c d hc hd]

/-- Independent moving-angle chord bound without any geodesic optimizer. -/
theorem fourChordRate (x1 x2 x3 x4 δ : ℝ) (h0 : 0 ≤ δ)
    (hs : δ ≤ x1+x2+x3+x4) :
    δ^2/8 ≤ (x1^2+x2^2+x3^2+x4^2)/2 := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ x1+x2+x3+x4+δ by linarith)
  nlinarith [sq_nonneg (x1-x2),sq_nonneg (x1-x3),sq_nonneg (x1-x4),
      sq_nonneg (x2-x3),sq_nonneg (x2-x4),sq_nonneg (x3-x4)]

theorem quenchedRateSqueeze (lo hi center v e₁ e₂ : ℝ)
    (h1 : center - e₁ ≤ lo) (h2 : hi ≤ center + e₂)
    (hl : lo ≤ v) (hr : v ≤ hi) :
    -(max e₁ e₂) ≤ v - center ∧ v - center ≤ max e₁ e₂ := by
  constructor
  · linarith [le_max_left e₁ e₂]
  · linarith [le_max_right e₁ e₂]

#print axioms fourArcCost
#print axioms fourChordRate
#print axioms quenchedRateSqueeze
end D06.SectorRate109
