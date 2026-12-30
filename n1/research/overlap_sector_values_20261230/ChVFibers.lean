import ChVPoints

/-!
# Testing a supplied sector realization on measurable sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

variable {n : ℕ} {Λ : Type} [MeasurableSpace Λ]

structure Coordinates (T : Theory) (μ : Measure Λ) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H))
    (φ : T.L → Λ → ℂ) (J : T.H → Λ → ℂ) (w : Set Λ → T.H) : Prop where
  vacuum : J T.Ω =ᵐ[μ] fun _ => 1
  diagonal : ∀ V u, Fixed T u → J (z V u) =ᵐ[μ] fun t => φ V t * J u t
  integral : ∀ u, Fixed T u → Integrable (J u) μ
  full : w univ = (T.Ω : T.H)
  indicator : ∀ A, MeasurableSet A → Fixed T (w A) ∧
    ∀ u, Fixed T u → ⟪w A,u⟫_ℂ = ∫ t in A, J u t ∂μ

structure FiberKernels (T : Theory) (μ : Measure Λ) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin n → T.L) (w : Set Λ → T.H) (F : Λ → (Fin n → E4) → ℂ) : Prop where
  regular : ∀ᵐ t ∂μ, ContinuousOn (F t) {x | Function.Injective x}
  integral : ∀ x : Fin n → E4, Function.Injective x → Integrable (fun t => F t x) μ
  reconstruction : ∀ A, MeasurableSet A →
    Reconstructs T D V (w A) T.Ω (fun x => ∫ t in A, F t x ∂μ)

def FiberClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ B : T.U.BorelCalculus, ∀ D, Realizes B D →
    ∀ {Λ : Type} [MeasurableSpace Λ] (μ : Measure Λ) φ J w, Coordinates T μ z φ J w →
    ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
      (∀ S, Reconstructs T D V (T.Ω : T.H) T.Ω S → ∀ x : Fin n → E4, Function.Injective x →
        S x = ∫ t, ∏ i, φ (V i) t ∂μ) ∧
      ∀ F, FiberKernels T μ D V w F →
        (∀ A, MeasurableSet A → ∀ x : Fin n → E4, Function.Injective x →
          ∫ t in A, F t x ∂μ = ∫ t in A, ∏ i, φ (V i) t ∂μ) ∧
        (∀ᵐ t ∂μ, ∀ x : Fin n → E4, Function.Injective x → F t x = ∏ i, φ (V i) t)

#print axioms ChiralValues.Coordinates
#print axioms ChiralValues.FiberKernels
#print axioms ChiralValues.FiberClaim
end ChiralValues
