import GaLaws

/-!
# Long-distance detection of the odd value and charge selection for arbitrary words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

open SectorValue

def SeparationClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Graded T → Total T M → T.φ ∈ M → γ T.φ = -T.φ →
    ∀ G, Implements T M γ G → ∀ E, Projection T E → ∀ z, Values T E z →
    ∀ f : Test, (∫ x, f x) = 1 →
      ⟪(T.Ω : T.H),(T.field T.φ f T.Ω : T.H)⟫_ℂ = 0 ∧
      (z T.φ ≠ 0 ↔ 0 < ‖z T.φ T.Ω‖ ^ 2) ∧
      ∀ {ι : Type} {F : Filter ι} {X : ι → E4}, Tendsto (fun i => ‖X i‖) F atTop →
        Tendsto (fun i => ⟪(T.field T.φ f T.Ω : T.H),T.U.trans (X i) (T.field T.φ f T.Ω)⟫_ℂ)
          F (𝓝 ((‖z T.φ T.Ω‖ ^ 2 : ℝ) : ℂ))

def SelectionClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L}, Seed T → Total T M →
    ∀ G, Implements T M γ G → ∀ E, Projection T E → ∀ z, Values T E z →
    ∀ l : List (T.L × ℂ), (∀ a ∈ l, a.1 ∈ M ∧ γ a.1 = a.2 • a.1) →
    let B := (l.map fun a => z a.1).prod
    let c := (l.map Prod.snd).prod
    act T G B = c • B ∧ (c ≠ 1 → ⟪(T.Ω : T.H),B T.Ω⟫_ℂ = 0)

#print axioms SectorSymmetry.SeparationClaim
#print axioms SectorSymmetry.SelectionClaim
end SectorSymmetry
