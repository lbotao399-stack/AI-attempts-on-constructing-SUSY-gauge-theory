import CoreClaim

/-!
# A single approximating sequence for the whole generated algebra
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

def SequenceClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (W : Submodule ℂ U.smooth), Stable U W → Total U W →
    ∀ v : U.smooth, ∃ u : ℕ → U.smooth, (∀ n, u n ∈ W) ∧
      ∀ A ∈ Algebra.adjoin ℂ (Set.range U.P),
        Tendsto (fun n => ‖(A (v-u n) : H)‖) atTop (𝓝 0)

#print axioms LocalCore.SequenceClaim
end LocalCore
