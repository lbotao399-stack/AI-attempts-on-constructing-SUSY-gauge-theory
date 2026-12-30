import WkTarget
import WkClock

/-!
# Specialization to the prescribed real time function and common test
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem specialize : Specialize := by
  intro T e ρ τ r p _ m η s k b i
  obtain ⟨g,c,t,a,d⟩ := real_clock (ρ := ρ) (r := r) (by linarith) η s b
  have z : (∫ x, (η x : ℂ)) = 1 := by rw [integral_complex_ofReal, i, ofReal_one]
  exact ⟨g,c,t,a,e d (ofRealCLM.contDiff.comp s)
    (k.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)) z⟩

#print axioms WeakWard.specialize
end WeakWard
