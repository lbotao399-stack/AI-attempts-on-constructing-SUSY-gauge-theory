import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SignedFlatHistorySingularity

theorem schur_scalar (a b d : ℝ) :
    d*(a+b)^2 ≤ (1+d)*(a^2+d*b^2) := by
  nlinarith [sq_nonneg (a-d*b)]

theorem signed_window (γ L g : ℝ) (hγ : 0<γ) (hL : 0<L) (hg : 0<g) :
    0 < min γ (γ^2*min 1 g/(2*L)) := by positivity

theorem signed_reserve (γ L g m : ℝ) (hγ : 0<γ) (hL : 0<L)
    (_hm : 0 < m) (h : m < γ^2*min 1 g/(2*L)) :
    L*m/γ^2 < min 1 g/2 := by
  have h1 := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp h
  apply (div_lt_iff₀ (by positivity : 0 < γ^2)).2
  nlinarith

theorem negative_constant (m L : ℝ) (hm : -1 < m) (hm' : m<0) (hL : 0<L) :
    L*m/(1+m)<0 := by
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL hm') (by linarith)

theorem exact_phase_cancel (N : ℝ) (hN : 1<N) :
    1+(N-1)*(-1/(N-1))=0 := by
  field_simp
  ring

theorem paired_inertia_change (a : ℕ) : a+2*2≠a := by omega

#print axioms schur_scalar
#print axioms signed_window
#print axioms signed_reserve
#print axioms negative_constant
#print axioms exact_phase_cancel
#print axioms paired_inertia_change
end SignedFlatHistorySingularity
