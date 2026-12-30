import AmPaired
import AmCoeff
import AmTotal

/-!
# The commutant sends every vacuum word of length zero to the fixed space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem invariant (s : Seed T) {B : T.H →L[ℂ] T.H} (h : Single T B) : Fixed T (B T.Ω) := by
  intro x
  apply total s
  intro A p
  obtain ⟨D,k,e⟩ := dual s p
  have j := MixedVacuum.coefficient s (as_forms s h) k e.symm
  have t := opposite T.U s.spectrum _ _ _ _ j (-x)
  rw [j,neg_neg] at t
  have r := j 0
  rw [neg_zero,Move.trans_zero,Move.trans_zero] at r
  exact t.trans r

#print axioms MixedVacuum.invariant
end MixedVacuum
