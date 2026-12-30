import AmProject
import AmTotal

/-!
# Approximate an invariant vector by projected compact polynomial vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem contract_fixed {u : T.H} (hu : Fixed T u) (v : T.H) :
    ‖(proj T v : T.H) - u‖ ≤ ‖v-u‖ := by
  have a : (proj T v : T.H) - u = proj T (v-u) := by
    refine fixed_eq (T := T) ?_ (fixed_proj _) ?_
    · intro x
      rw [map_sub,fixed_proj v x,hu x]
    · intro y p
      rw [test_proj p,inner_sub_right,inner_sub_right,test_proj p]
  rw [a]
  exact proj_norm _

theorem approximate (s : Seed T) {u : T.H} (hu : Fixed T u) {ε : ℝ} (h : 0 < ε) :
    ∃ A ∈ localPoly T, ‖(proj T (A T.Ω) : T.H) - u‖ < ε := by
  obtain ⟨v,d,w,hw,rfl⟩ := Metric.dense_iff.mp s.total u ε h
  obtain ⟨A,p,rfl⟩ := (vector_iff _).mp hw
  refine ⟨A,p,(contract_fixed hu _).trans_lt ?_⟩
  change dist (A T.Ω : T.H) u < ε at d
  rwa [dist_eq_norm] at d

#print axioms MixedVacuum.contract_fixed
#print axioms MixedVacuum.approximate
end MixedVacuum
