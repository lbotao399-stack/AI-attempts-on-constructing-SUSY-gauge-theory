import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
namespace LiteralAirFullCurrentPhaseObstruction

/-- Exact restoration of the leading factor after full relative
normalization, with the stated inverse order. -/
theorem relative_restore {R : Type*} [CommRing R] (J Z Rt Ut _R0 U0 U0i R0i Uti : R)
    (hJ : J=Z*Rt*Ut) (hu : U0i*U0=1) (ht : Ut*Uti=1) :
    (J*U0i*R0i)*U0*Uti=Z*Rt*R0i := by
  rw [hJ]
  calc
    _ = (Z*Rt*R0i)*(U0i*U0)*(Ut*Uti) := by ring
    _ = _ := by rw [hu,ht,mul_one,mul_one]

/-- Relative units whose norm and inverse norm are at most two preserve
the exponentially large leading lower, never subtracting two large norms. -/
theorem unit_lower (lead full a b : ℝ)
    (hf : 0≤full) ( _ha : 0≤a) (hb : 0≤b)
    (hA : a≤2) (hB : b≤2) (h : lead≤full*a*b) :
    lead/4≤full := by
  have h1 : a*b≤4 := by
    calc
      _ ≤ 2*b := mul_le_mul_of_nonneg_right hA hb
      _ ≤ 2*2 := mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = _ := by norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 hf
  rw [←mul_assoc] at h2
  linarith [h.trans h2]

/-- Exact old real enforced factor on the good plateau: no claim for its
separate signed terms when the guard is not one. -/
theorem guard_plateau (E g : ℝ) (hg : g=1) :
    Real.exp (-E*g)-1=Real.exp (-E)-1 := by simp [hg]

/-- Triangle for extracting a real test after the constant/quadratic
subtractions. -/
theorem real_template (lead a b c d : ℝ) (h : lead≤a+b+c+d) :
    (lead-c-d)/2≤max a b := by
  have ha := le_max_left a b
  have hb := le_max_right a b
  linarith

/-- Weighted conjugation operator reserve in the Air-square-root proof. -/
theorem contraction_margin (k L e : ℝ) (hL : 0<L)
    (hk : 0<k) (he : e≤k/(2*L)) :
    1-k/L+e≤1-k/(2*L) ∧ 1-k/(2*L)<1 := by
  have hpos := div_pos hk (mul_pos (by norm_num : (0:ℝ)<2) hL)
  have hEq : k/L=2*(k/(2*L)) := by field_simp
  constructor <;> linarith

#print axioms relative_restore
#print axioms unit_lower
#print axioms guard_plateau
#print axioms real_template
#print axioms contraction_margin
end LiteralAirFullCurrentPhaseObstruction
