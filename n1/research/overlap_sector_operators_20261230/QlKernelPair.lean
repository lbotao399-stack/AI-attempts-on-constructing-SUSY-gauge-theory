import QlEnd

/-!
# Every joint-kernel vector smooths to smooth joint-kernel vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem smear_zero (s : Seed T) (d : Data T) (v : T.H)
    (h : ∀ a, let A := (op T (T.Q a)).closure
              (v,0) ∈ A.graph ∧ (v,0) ∈ A.adjoint.graph)
    (f : Test) (a : Fin 2) :
    let u : T.U.smooth := ⟨_,Band.smear_mem_smooth T.U f v⟩
    T.Q a u = 0 ∧ T.Qb a u = 0 := by
  have e := dual_row d a
  have j : WeakPair T (T.Q a) (v,0) := (test s d a v 0).2.mp (h a).2
  have k : WeakPair T (-T.Qb a) (v,0) := by
    intro z m
    rw [LinearMap.neg_apply,Submodule.coe_neg,inner_neg_left]
    exact (test s d a v 0).1.mp (h a).1 z m
  have q := smooth_pair s (dotted d a).neg e.symm (v,0) k f
  have b := smooth_pair s (direct d a) e (v,0) j f
  simp only [map_zero,LinearMap.neg_apply,Submodule.coe_neg,neg_eq_zero] at q b
  exact ⟨Subtype.ext q,Subtype.ext b⟩

#print axioms ChargeLift.smear_zero
end ChargeLift
