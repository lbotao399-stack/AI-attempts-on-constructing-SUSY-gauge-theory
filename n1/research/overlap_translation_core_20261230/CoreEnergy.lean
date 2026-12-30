import CoreJoint
import CoreWords

/-!
# Recover every energy seminorm from norm totality and covariance
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

omit [CompleteSpace H] in
theorem energy_mem (U : PoincareRep H) (k : ℕ) :
    U.energy k ∈ Algebra.adjoin ℂ (Set.range U.P) := by
  unfold PoincareRep.energy
  exact pow_mem (add_mem (one_mem _) (Algebra.subset_adjoin (Set.mem_range_self 0))) k

theorem cyclic : Cyclic := by
  intro T h d v k s hs
  obtain ⟨w,hw,b⟩ := joint T.U T.localVectors (stable h) d
    (fun _ : Unit => T.U.energy k) (fun _ => energy_mem _ _) v s hs
  exact ⟨w,hw,b ()⟩

#print axioms LocalCore.energy_mem
#print axioms LocalCore.cyclic
end LocalCore
