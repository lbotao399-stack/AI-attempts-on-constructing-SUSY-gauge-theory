import GaClaim

/-!
# Norm invariance on all finite superpositions of old words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

def NormInvariant (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop :=
  ∀ c : {l // Allowed T M l} →₀ ℂ,
    ‖Finsupp.linearCombination ℂ (fun l : {l // Allowed T M l} =>
      result T (changeLabels T γ l.1)) c‖ =
    ‖Finsupp.linearCombination ℂ (fun l : {l // Allowed T M l} => result T l.1) c‖

def NormClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    NormInvariant T M γ ↔ Gram T M γ

#print axioms SectorSymmetry.NormInvariant
#print axioms SectorSymmetry.NormClaim
end SectorSymmetry
