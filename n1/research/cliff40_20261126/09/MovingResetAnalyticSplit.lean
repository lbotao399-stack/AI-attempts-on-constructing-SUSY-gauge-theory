import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MovingResetAnalyticSplit

/-- Exact positive-cut decomposition with the same scalar probability. -/
theorem cut_split {R : Type*} [CommRing R] (p q tail : R) :
    (1-p)*q+tail=q+(tail-p*q) := by ring

/-- A deterministic rare amplitude pays the declared extra real-read fee. -/
theorem rare_fee (β c l : ℝ) (h : l≤c*β/2) :
    Real.exp (-c*β)*Real.exp l ≤ Real.exp (-c*β/2) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The Taylor algebra retains the uncut body when the cut conditional body is one. -/
theorem body_one {R : Type*} [CommRing R] (p : R) :
    (1-p)*1+p=1 := by ring

#print axioms cut_split
#print axioms rare_fee
#print axioms body_one
end MovingResetAnalyticSplit
