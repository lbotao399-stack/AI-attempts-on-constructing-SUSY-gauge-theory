import GnGraphClaim
import DmPoly

/-!
# The closed graph relation is single-valued
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

theorem closable : ClosableClaim := by
  intro T s φ Q h
  letI := Q.normed
  letI := Q.inner
  intro A y hy
  have e (v : LinearMap.range Q.read) : ⟪(v : Q.H),y⟫_ℂ = 0 := by
    let d := Q.act (rev s A) v
    let K := {z : Q.H × Q.H | ⟪(v : Q.H),z.2⟫_ℂ = ⟪(d : Q.H),z.1⟫_ℂ}
    have c : IsClosed K := isClosed_eq (by fun_prop) (by fun_prop)
    have i : ((0,y) : Q.H × Q.H) ∈ K := by
      refine closure_minimal ?_ c hy
      rintro _ ⟨w,rfl⟩
      exact h.2.2.2.1 A (rev s A) (rev_adj s A) w v
    exact (show ⟪(v : Q.H),y⟫_ℂ = ⟪(d : Q.H),(0 : Q.H)⟫_ℂ from i).trans (inner_zero_right _)
  have u : (fun z : Q.H => ⟪z,y⟫_ℂ) = fun _ => (0:ℂ) := by
    apply Continuous.ext_on Q.dense (by fun_prop) (by fun_prop)
    rintro _ ⟨A,rfl⟩
    exact e (Q.read.rangeRestrict A)
  exact inner_self_eq_zero.mp (congrFun u y)

#print axioms SectorGNS.closable
end SectorGNS
