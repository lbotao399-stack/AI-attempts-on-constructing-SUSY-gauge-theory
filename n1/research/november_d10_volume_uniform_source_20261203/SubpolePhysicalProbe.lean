import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

namespace SubpolePhysicalProbe

theorem mobius_probe {A : Type} [Ring A] (D Dp R L P H : A)
    (hR : R = 1 + L * D) (hD : Dp * R = D)
    (hH : (1 + P * L) * H = P) :
    (Dp + P) * R = (1 + P * L) * (D + H) := by
  calc
    (Dp + P) * R = D + P * (1 + L * D) := by rw [add_mul, hD, hR]
    _ = (1 + P * L) * D + P := by noncomm_ring
    _ = (1 + P * L) * (D + H) := by rw [mul_add, hH]

theorem contact_inverse {A : Type} [Ring A] (D X L Y : A)
    (hX : D * X = 1) (hY : Y = (1 + L * D) * X) :
    X = Y - L := by
  rw [hY, add_mul, one_mul, mul_assoc, hX, mul_one]
  noncomm_ring

theorem good_bad_combination
    (nGood nBad pGood pBad whole K P E : ℝ)
    (hK : 0 ≤ K) (hWhole : pGood + pBad = whole)
    (hN : nGood ≤ K * pGood) (hNB : nBad ≤ E)
    (hP : |whole| ≤ P) (hPB : |pBad| ≤ E) :
    nGood + nBad ≤ K * P + (1 + K) * E := by
  have hG : pGood ≤ P + E := by
    have h1 := le_abs_self whole
    have h2 := neg_le_abs pBad
    linarith
  have h2 := mul_le_mul_of_nonneg_left hG hK
  nlinarith

theorem late_error (β c q : ℝ) (hβ : 0 ≤ β)
    (h : 2*q ≤ c*β) :
    Real.exp (-c*β^2 + q*β) ≤ Real.exp (-c*β^2/2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right h hβ]

#print axioms mobius_probe
#print axioms contact_inverse
#print axioms good_bad_combination
#print axioms late_error

end SubpolePhysicalProbe
