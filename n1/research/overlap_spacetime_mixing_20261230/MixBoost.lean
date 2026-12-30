import GoT.Defs

/-!
# A real one-parameter curve of spin boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

open Complex Matrix

def root (t : ℝ) : ℝ := √(1+t^2)

theorem root_sq (t : ℝ) : root t ^ 2 = 1+t^2 :=
  Real.sq_sqrt (by positivity)

def mat (j : Fin 3) (t : ℝ) : M2 :=
  (root t : ℂ) • 1 + (t : ℂ) • pauli j.succ

theorem determinant (j : Fin 3) (t : ℝ) : (mat j t).det = 1 := by
  have e : (root t : ℂ) ^ 2 = 1+(t:ℂ)^2 := by exact_mod_cast root_sq t
  fin_cases j <;> simp [mat,pauli,det_fin_two]
  · linear_combination e
  · linear_combination e + (t:ℂ)^2 * Complex.I_sq
  · linear_combination e

def boost (j : Fin 3) (t : ℝ) : SL2 := ⟨mat j t,determinant j t⟩

theorem boost_cont (j : Fin 3) : Continuous (boost j) := by
  apply Continuous.subtype_mk
  unfold mat root
  fun_prop

theorem boost_zero (j : Fin 3) : boost j 0 = 1 := by
  apply Subtype.ext
  change mat j 0 = 1
  simp [mat,root]

#print axioms SpacetimeMixing.root
#print axioms SpacetimeMixing.root_sq
#print axioms SpacetimeMixing.mat
#print axioms SpacetimeMixing.determinant
#print axioms SpacetimeMixing.boost
#print axioms SpacetimeMixing.boost_cont
#print axioms SpacetimeMixing.boost_zero
end SpacetimeMixing
