import MixClaim
import MixLocal
import WkTarget

/-!
# Cluster statements under weak local Ward inputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def ReducedClaim : Prop :=
  ∀ {T : Theory}, LocalStress.Seed T → VacuumBalance.Core T → LocalCore.Outer T →
    WeakWard.Inputs T →
    Mixing T.U (T.Ω : T.H) ∧
    ∀ {ι : Type} {F : Filter ι} {X : ι → E4},
      Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop →
      ∀ A ∈ localPoly T, ∀ v w : T.U.smooth, Cluster T A v w F X

#print axioms SpacetimeMixing.ReducedClaim
end SpacetimeMixing
