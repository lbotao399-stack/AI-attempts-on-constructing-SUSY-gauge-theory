import CoreShift
import CoreClaim
import CoreIntegral

/-!
# Jointly smeared graphs belong to the closure of the local graph
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem orbit (U : PoincareRep H) (W : Submodule ℂ U.smooth) (s : Stable U W)
    (A : ι → Module.End ℂ U.smooth) (a : ∀ i, A i ∈ Algebra.adjoin ℂ (Set.range U.P))
    (v : U.smooth) (hv : v ∈ W) (f : Test) :
    (fun i => smear U f (A i v)) ∈ (W.map (evaluate U A)).topologicalClosure := by
  apply absorb
  intro x
  refine ⟨U.move x v,s v hv x,?_⟩
  funext i
  exact intertwine U _ (a i) x v

theorem smoothed (U : PoincareRep H) (W : Submodule ℂ U.smooth) (s : Stable U W)
    (d : Total U W) (A : ι → Module.End ℂ U.smooth)
    (a : ∀ i, A i ∈ Algebra.adjoin ℂ (Set.range U.P)) (v : U.smooth) (f : Test) :
    (fun i => smear U f (A i v)) ∈ (W.map (evaluate U A)).topologicalClosure := by
  choose g e using fun i => push U (A i) (a i) f
  let B := fun y : H => fun i => smear U (g i) y
  have c : Continuous B := continuous_pi fun i => (smear U (g i)).continuous
  have q : ∀ w : U.smooth, B w = fun i => smear U f (A i w) :=
    fun w => funext fun i => (e i w).symm
  rw [← q v]
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage c) (d v)
  rintro _ ⟨w,hw,rfl⟩
  change B (w : H) ∈ (W.map (evaluate U A)).topologicalClosure
  rw [q]
  exact orbit U W s A a w hw f

#print axioms LocalCore.orbit
#print axioms LocalCore.smoothed
end LocalCore
