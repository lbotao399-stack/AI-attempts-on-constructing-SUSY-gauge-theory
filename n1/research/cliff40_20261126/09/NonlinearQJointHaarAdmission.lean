import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace NonlinearQJointHaarAdmission

/-- Both source-site tree tests follow from one explicit sufficient margin. -/
theorem both_trees (g k1 k2 : ℝ)
    (hg : 0≤g) (_h1 : 0≤k1) (h2 : 0≤k2)
    (h : (k1+k2)*g < 1) :
    k1*g < 1 ∧ k2*(g/(1-k1*g)) < 1 := by
  have hg2 : 0≤k2*g := mul_nonneg h2 hg
  have ht : k1*g <1 := by nlinarith
  refine ⟨ht, ?_⟩
  have hp : 0 < 1-k1*g := by linarith
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hp).2
  nlinarith

/-- Square-zero even labels expand exactly without an exponential inflation. -/
theorem squarezero_atom {R : Type*} [Ring R] (a : R) (h : a*a=0) :
    (1+a)*(1-a)=1 := by
  calc
    (1+a)*(1-a)=1-a*a := by noncomm_ring
    _ = 1 := by rw [h, sub_zero]

/-- A marked coefficient can be extracted at unit size, paying only the
chosen one-marker proof weight, without changing original physical radii. -/
theorem mark_extract (a b w : ℝ) (ha : 0≤a) (_hb : 0≤b)
    (hw : 0<w) (h : a+w*b≤1) : b≤1/w := by
  apply (le_div_iff₀ hw).2
  nlinarith

/-- At the level of actual selected path incidence each degree-two interior
vertex must use both adjacent edges, with no multiplicity. -/
theorem path_deficit (a b : ℕ) (ha : a≤1) (hb : b≤1)
    (h : a+b=2) : a=1 ∧ b=1 := by omega

/-- The fixed two-color missing slots enforce unique alternating edge colors. -/
theorem alternate_colors (a b : ℕ) (ha : a=1 ∨ a=2)
    (hb : b=1 ∨ b=2) (h : a≠b) : a+b=3 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega

/-- Uniform-gap skew block toy, checked without commuting its matrix entries. -/
theorem toy_inverse {R : Type*} [Ring R] (e : R) :
    e*0 + 1*1 = 1 ∧ e*(-1)+1*e=0 ∧ (-1)*0+0*1=0 ∧ (-1)*(-1)+0*e=1 := by
  simp

#print axioms both_trees
#print axioms squarezero_atom
#print axioms mark_extract
#print axioms path_deficit
#print axioms alternate_colors
#print axioms toy_inverse
end NonlinearQJointHaarAdmission
