import MixAxis

/-!
# The linear and quadratic Pauli terms in a boost
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

open Complex Matrix

theorem anticommutator (j : Fin 3) (x : E4) :
    pauli j.succ * mink x + mink x * pauli j.succ = (2 : ℂ) • mink (mix j x) := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>
    simp [mink,pauli,Fin.sum_univ_four,
      mix,axis_apply,Complex.ext_iff] <;> ring

theorem quadratic (j : Fin 3) (x : E4) :
    pauli j.succ * mink x * pauli j.succ + mink x = (2 : ℂ) • mink (plane j x) := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>
    simp [mink,pauli,Fin.sum_univ_four,
      plane,axis_apply,Complex.ext_iff] <;> ring

#print axioms SpacetimeMixing.anticommutator
#print axioms SpacetimeMixing.quadratic
end SpacetimeMixing
