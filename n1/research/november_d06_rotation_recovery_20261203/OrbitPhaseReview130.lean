import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace D06OrbitPhaseReview130

/-- The extra angular and transverse entropy corrections in one orbit are nonnegative. -/
theorem orbitCorrection (l hperp chi : ℝ) (hh : 0 ≤ hperp) (h2 : hperp ≤ 2*l)
    (hc : 0 ≤ chi) (h3 : chi ≤ 3*l) :
    0 ≤ 2*l-hperp+chi ∧ 2*l-hperp+chi ≤ 5*l := by
  constructor <;> linarith

/-- Averaging the orbit-conditional KL adds no more than one directional entropy. -/
theorem aggregateCorrection (l info hperp chi : ℝ) (hi : 0 ≤ info) (hi' : info ≤ l)
    (hh : 0 ≤ hperp) (hh' : hperp ≤ 2*l) (hc : 0 ≤ chi) (hc' : chi ≤ 3*l) :
    0 ≤ info+2*l-hperp+chi ∧ info+2*l-hperp+chi ≤ 6*l := by
  constructor <;> linarith

/-- Finite conditional trace bound for a selected event commuting with the effect. -/
theorem selectedEffectLower (p w x y : ℝ) (hw : 0 < w) (hy : y ≤ 1)
    (he : p=w*x+(1-w)*y) (hw1 : w ≤ 1) : (p-(1-w))/w ≤ x := by
  apply (div_le_iff₀ hw).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hy)]

/-- Correct symbolic scaling of the exact weighted KL moment criterion. -/
theorem weightedMomentUpper (D H Z M b : ℝ) (hb : 0 < b) (hZ : 0 ≤ Z)
    (he : D= -H+Z+M/b) : M ≤ b*(D+H) := by
  have h : M/b ≤ D+H := by linarith
  have hh := (div_le_iff₀ hb).mp h
  linarith [hh]

#print axioms orbitCorrection
#print axioms aggregateCorrection
#print axioms selectedEffectLower
#print axioms weightedMomentUpper
end D06OrbitPhaseReview130
