import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite budgets only, not a formalization of Haar, conditional measures or the Pfaffian. -/
namespace D06.Sector109

theorem cayleyFourChord (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ 1 / 56) :
    9 / 8 * (7 * t) ≤ 8 * t * (1 - t^2) / (1 + t^2)^2 := by
  have h2 : t^2 ≤ 1/1000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1/56 + t by linarith)]
  have h4 : t^2*t^2 ≤ (1/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (1/1000 : ℝ) + t^2 by nlinarith [sq_nonneg t])]
  have hr : (9/8:ℝ)*7*(1+t^2)^2 ≤ 8*(1-t^2) := by nlinarith
  apply (le_div_iff₀ (by positivity : 0 < (1 + t^2)^2)).2
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]

theorem redRefresh (δ initial target drift : ℝ) (hδ : 0 < δ)
    (hi : initial ≤ δ / 32) (ht : 9 / 8 * δ ≤ target) (hd : drift ≤ 4 * (δ / 128)) :
    δ < target - initial - drift := by linarith

theorem greenRefresh (δ initial drift : ℝ) (hδ : 0 < δ)
    (hi : initial ≤ δ / 32) (hd : drift ≤ 3 * (2 * δ / 7 + δ / 128)) :
    initial + drift < δ := by linarith

theorem noiseChange (a b h : ℝ) (hh : 0 ≤ h) :
    h / 2 * (a+b)^2 ≤ h*a^2 + h*b^2 := by
  nlinarith [mul_nonneg hh (sq_nonneg (a-b))]

theorem refreshedMass (g bad tail floor mass : ℝ) (hg : 3/4 ≤ g)
    (hb : bad ≤ 1/4) (hf : 0 ≤ floor) (hm : (g-bad)*floor ≤ mass)
    (ht : tail ≤ mass/8) : floor/2 ≤ mass ∧ 7/8*mass ≤ mass-tail := by
  constructor
  · nlinarith [mul_nonneg hf (show 0 ≤ g-bad-1/2 by linarith)]
  · linarith

theorem exactEnergyDifference (x h d a : ℝ) (h0 : 0 ≤ h)
    (hX : x = h / 2 * a^2) :
    h / 2 * (a+d)^2 - x = h*a*d + h*d^2/2 ∧ 0 ≤ h*d^2 := by
  constructor
  · rw [hX]; ring
  · positivity

theorem leadingRate (d t : ℝ) :
    4 * ((d/t)^2 / 2) = 2 * d^2/t^2 := by
  rw [div_pow]
  ring

theorem pairedCost (c B L : ℝ) (hc : c ≤ 1) (hB : B ≤ L) :
    -(1-c)*L ≤ (c-1)*B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hB)]

theorem pairedScore (plus minus orig c : ℝ) (h : plus+minus = 2*c*orig) :
    ((plus-orig) + (minus-orig))/2 = (c-1)*orig := by linarith

#print axioms pairedCost
#print axioms pairedScore
#print axioms exactEnergyDifference
#print axioms leadingRate
#print axioms cayleyFourChord
#print axioms redRefresh
#print axioms greenRefresh
#print axioms noiseChange
#print axioms refreshedMass
end D06.Sector109
