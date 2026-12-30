import GaSource
import GsClaim

/-!
# The field coordinates and the induced transformation on the commutant spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

def FieldMap (T : Theory) {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (ρ : T.L →ₗ[ℂ] C(X,ℂ)) : Prop :=
  ∀ V, Lifts T (z V) (g.symm (ρ V)).val

def Induces (T : Theory) {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (G : T.H ≃ₗᵢ[ℂ] T.H) (σ : X ≃ₜ X) : Prop :=
  ∀ B C : S, C.val = SectorSymmetry.act T G B.val → ∀ x, g B (σ x) = g C x

def FieldClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)),
    AlgebraOf T S → Seed T → Graded T →
    ∀ E, Projection T E → ∀ z, Values T E z → ∃! ρ, FieldMap T g z ρ

def TransportClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S → Symmetry T g μ →
    ∀ {M : Submodule ℂ T.L} {γ : T.L → T.L},
    Seed T → Graded T → Stable T M → Total T M → Fourth T M γ →
    ∀ G, Implements T M γ G →
    ∃! σ : X ≃ₜ X, MeasurePreserving σ μ μ ∧ Induces T g G σ ∧
      (∀ x, σ (σ (σ (σ x))) = x) ∧
      ∀ E, Projection T E → ∀ z, Values T E z → ∀ ρ, FieldMap T g z ρ →
        ∀ V ∈ M, ∀ x, ρ V (σ x) = ρ (γ V) x

def ReadClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
    AlgebraOf T S → Isometry g → Readout T g μ → Seed T → Graded T →
    ∀ E, Projection T E → ∀ z, Values T E z → ∀ ρ, FieldMap T g z ρ → ∀ V,
    ‖ρ V‖ = ‖z V‖ ∧ (∀ x, ‖ρ V x‖ ≤ ‖z V‖) ∧
    (∀ x, ρ (T.star V) x = conj (ρ V x)) ∧
    (∀ n : ℕ, ∫ x, ρ V x ^ n ∂μ = ⟪(T.Ω : T.H),(z V ^ n) T.Ω⟫_ℂ) ∧
    (∫ x, ‖ρ V x‖ ^ 2 ∂μ = ‖z V T.Ω‖ ^ 2) ∧
    (z V ≠ 0 ↔ 0 < μ {x | ρ V x ≠ 0})

#print axioms SectorSign.FieldMap
#print axioms SectorSign.Induces
#print axioms SectorSign.FieldClaim
#print axioms SectorSign.TransportClaim
#print axioms SectorSign.ReadClaim
end SectorSign
