import CorePush
import GoT.Lib.Point

/-!
# Every polynomial in momentum is covariant under translations
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem intertwine (U : PoincareRep H) (A : Module.End ℂ U.smooth)
    (h : A ∈ Algebra.adjoin ℂ (Set.range U.P)) (x : E4) (v : U.smooth) :
    (A (U.move x v) : H) = U.trans x (A v) := by
  apply eq_of_smear
  intro f
  obtain ⟨g,e⟩ := push U A h f
  rw [e,smear_trans,e]
  exact smear_trans U g v x

def evaluate (U : PoincareRep H) (A : ι → Module.End ℂ U.smooth) :
    U.smooth →ₗ[ℂ] (ι → H) :=
  LinearMap.pi (fun i => U.smooth.subtype ∘ₗ A i)

omit [CompleteSpace H] [Fintype ι] in
theorem evaluate_apply (U : PoincareRep H) (A : ι → Module.End ℂ U.smooth)
    (v : U.smooth) (i : ι) : evaluate U A v i = (A i v : H) := rfl

#print axioms LocalCore.intertwine
#print axioms LocalCore.evaluate
#print axioms LocalCore.evaluate_apply
end LocalCore
