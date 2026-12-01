import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ActualFlatLiteralW4GasObstruction

theorem two_direction_ratio (a b L : ℝ) (hL : 0<L)
    (ha : 1/(2*L^2) ≤ a) (hb : 1/(2*L^2) ≤ b) :
    1/(1+4*L^2) ≤ a*b/(a+b+a*b) := by
  have hpos : 0 < 1/(2*L^2) := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le hpos ha
  have hb0 : 0 < b := lt_of_lt_of_le hpos hb
  have hp : 0 < a+b+a*b := by positivity
  apply (div_le_div_iff₀ (by positivity : 0 < 1+4*L^2) hp).2
  have h1 : 1 ≤ a*(2*L^2) := by
    have hx := (div_le_iff₀ (by positivity : 0 < 2*L^2)).1 ha
    linarith
  have h2 : 1 ≤ b*(2*L^2) := by
    have hx := (div_le_iff₀ (by positivity : 0 < 2*L^2)).1 hb
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hb0.le
  have h4 := mul_le_mul_of_nonneg_right h2 ha0.le
  nlinarith only [h3,h4]

theorem deficit_three :
    (3-3:ℝ)/(2*3)+1/(2*3*(1+4*3^2)) = 1/222 := by norm_num

theorem deficit_large (L : ℝ) (hL : 5 ≤ L) :
    1/5 ≤ (L-3)/(2*L)+1/(2*L*(1+4*L^2)) := by
  have hp : 0<L := by linarith
  have h1 : 1/5 ≤ (L-3)/(2*L) := by
    apply (le_div_iff₀ (by positivity : 0<2*L)).2
    linarith
  exact h1.trans (le_add_of_nonneg_right (by positivity))

theorem positive_gap : (0:ℝ) < 1/222-1/288 := by norm_num

theorem covariance_gap_to_operator (s t d κ : ℝ)
    (hd : 0 ≤ d) (_hs : 0 ≤ s) (ht : 0 ≤ t) (hs2 : s ≤ 2) (ht2 : t ≤ 2)
    (h : κ ≤ s*t*d) : κ/4 ≤ d := by
  have hst : s*t ≤ 4 := by nlinarith only [mul_le_mul hs2 ht2 ht (by norm_num : (0:ℝ)≤2)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hst hd]

theorem rms_margin (d e κ : ℝ) (h : κ/4 ≤ d+e) (he : e≤κ/8) :
    κ/8 ≤ d := by linarith

theorem rooted_upper (γ δ v q h : ℝ) (hv : 0<v) (hδ : 0<δ)
    (hq : q<1) (hh : 0<h) (hg : 4*v*γ/δ ≤ q) :
    γ/(h^2*(1-q)) ≤ δ*q/(4*v*h^2*(1-q)) := by
  have hp : 0<h^2*(1-q) := by positivity
  have hp2 : 0<4*v*h^2*(1-q) := by positivity
  apply (div_le_div_iff₀ hp hp2).2
  have hx := (div_le_iff₀ hδ).1 hg
  calc
    γ * (4*v*h^2*(1-q)) = (4*v*γ)*(h^2*(1-q)) := by ring
    _ ≤ (q*δ)*(h^2*(1-q)) := mul_le_mul_of_nonneg_right hx hp.le
    _ = δ*q*(h^2*(1-q)) := by ring

theorem contradictory_price (κ b h : ℝ) (hh : 0<h)
    (hl : κ/8 ≤ b/h^2) (hu : b < (κ/8)*h^2) : False := by
  have hx := (le_div_iff₀ (by positivity : 0<h^2)).1 hl
  linarith
#print axioms two_direction_ratio
#print axioms deficit_three
#print axioms deficit_large
#print axioms positive_gap
#print axioms covariance_gap_to_operator
#print axioms rms_margin
#print axioms rooted_upper
#print axioms contradictory_price
end ActualFlatLiteralW4GasObstruction
