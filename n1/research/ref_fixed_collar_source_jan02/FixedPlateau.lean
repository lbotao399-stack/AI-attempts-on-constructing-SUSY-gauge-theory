import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

noncomputable section
open scoped ContDiff

def cutoffPlateau (t : ℝ) : ℝ := Real.smoothTransition ((4/3:ℝ)*(1-t))

theorem cutoffPlateau_smooth : ContDiff ℝ ∞ cutoffPlateau :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutoffPlateau_range (t : ℝ) : 0 ≤ cutoffPlateau t ∧ cutoffPlateau t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cutoffPlateau_one {t : ℝ} (h : t≤1/4) : cutoffPlateau t=1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem cutoffPlateau_zero {t : ℝ} (h : 1≤t) : cutoffPlateau t=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem cutoffPlateau_support {r t : ℝ} (hr : 0<r) (ht : 0≤t)
    (h : cutoffPlateau (t^2/r^2)≠0) : t<r := by
  by_contra! h'
  apply h
  apply cutoffPlateau_zero
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  nlinarith

theorem cutoffPlateau_small {r t : ℝ} (hr : 0<r) (ht : 0≤t) (h : t≤r/2) :
    cutoffPlateau (t^2/r^2)=1 := by
  apply cutoffPlateau_one
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  nlinarith [pow_le_pow_left₀ ht h 2]

#print axioms cutoffPlateau_smooth
#print axioms cutoffPlateau_range
#print axioms cutoffPlateau_one
#print axioms cutoffPlateau_zero
#print axioms cutoffPlateau_support
#print axioms cutoffPlateau_small
