import SiTarget
import CyMomentClaim

/-!
# An odd-moment test for the Euclidean reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open SectorSign SectorSymmetry CyclicSpectrum
namespace SignedMoments
variable {T : Theory}

def Selection (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop :=
  ∃ (G : T.H ≃ₗᵢ[ℂ] T.H) (E : T.H → T.U.smooth) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H))
    (ρ : T.L →ₗ[ℂ] C(X,ℂ)) (σ : X ≃ₜ X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H)
    (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth), ∃ J w,
    SectorSymmetry.Implements T M γ G ∧ Projection T E ∧ Values T E z ∧ FieldMap T g z ρ ∧
    Induces T g G σ ∧ (∀ V ∈ M, ∀ x, ρ V (σ x) = ρ (γ V) x) ∧
    Realization T g μ U ∧ Realizes B D ∧ Signs μ (ρ T.φ) σ ∧
    Coordinates T μ z (fun V => ρ V) J w ∧ Equations T μ D (fun V => ρ V) w ∧
    (z T.φ ≠ 0 ↔ 0 < μ {x | ρ T.φ x ≠ 0}) ∧
    (∀ n : ℕ, Chiral T T.φ →
      (∃ F, Reconstructs T D (fun _ : Fin n => T.φ) (T.Ω : T.H) T.Ω F) ∧
      ∀ F, Reconstructs T D (fun _ : Fin n => T.φ) (T.Ω : T.H) T.Ω F →
        ∀ x : Fin n → E4, Function.Injective x →
          F x = (∫ t, ρ T.φ t ^ n ∂μ) ∧ (Odd n → F x = 0))

def SelectionClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}, Seed T → Graded T → ‖(T.Ω : T.H)‖ = 1 →
    Charges T M V k γ → Total T M → Invariance T M γ →
    ChargeLift.Data T → T.a ≠ 0 → EnergyBound T → Spin T →
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X),
      letI := t
      letI := m
      ∃ h : CompactSpace X, letI := h
      T2Space X ∧ BorelSpace X ∧
      ∃ (S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)) (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X),
        AlgebraOf T S ∧ Isometry g ∧ Readout T g μ ∧
        (∀ ν : Measure X, Readout T g ν → ν = μ) ∧
        (∀ A : Set X, IsOpen A → A.Nonempty → 0 < μ A) ∧
        Density T g μ ∧ Symmetry T g μ ∧ Selection T g μ M γ

#print axioms SignedMoments.Selection
#print axioms SignedMoments.SelectionClaim
end SignedMoments
