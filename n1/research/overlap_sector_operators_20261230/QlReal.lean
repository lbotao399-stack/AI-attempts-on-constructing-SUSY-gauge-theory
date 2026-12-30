import QlLinear
import QlRealData
import QlEnd

/-!
# Essential self-adjointness and local cores of all real supercharges
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem row_real (d : Data T) (c : Fin 2 → ℂ) : Row T (realCharge T c) := by
  have r (a : Fin 2) := ((direct d a).scale (c a)).add ((dotted d a).neg.scale (conj (c a)))
  rw [realCharge,Fin.sum_univ_two]
  exact (r 0).add (r 1)

theorem symmetric (d : Data T) (c : Fin 2 → ℂ) :
    Dual T (realCharge T c) (realCharge T c) := by
  have r (a : Fin 2) :
      Dual T (c a • T.Q a + conj (c a) • (-T.Qb a))
        (c a • T.Q a + conj (c a) • (-T.Qb a)) := by
    have e := (dual_row d a).scale (c a)
    have j := e.add e.symm
    rwa [add_comm (conj (c a) • (-T.Qb a))] at j
  rw [realCharge,Fin.sum_univ_two]
  exact (r 0).add (r 1)

theorem stable {A : Module.End ℂ T.U.smooth} (s : Seed T) (r : Row T A) :
    ∀ v ∈ T.localVectors, A v ∈ T.localVectors := by
  intro v l
  obtain ⟨P,p,rfl⟩ := (vector_iff _).mp l
  obtain ⟨D,k,f⟩ := varied r p
  exact (vector_iff _).mpr ⟨D,k,(f _ s.vacuum_trans).symm⟩

theorem real : RealClaim := by
  intro T s d c
  have e := symmetric d c
  have k := row_real d c
  have b := closable s k e
  refine ⟨b,b.closure_isClosed,adjoint s k k e,core s k k e,stable s k,?_⟩
  intro B h
  exact ⟨pass_closure b (smooth_graph s k e h),pass_closure b (smooth_graph s k e (star_test s h))⟩

#print axioms ChargeLift.row_real
#print axioms ChargeLift.symmetric
#print axioms ChargeLift.stable
#print axioms ChargeLift.real
end ChargeLift
