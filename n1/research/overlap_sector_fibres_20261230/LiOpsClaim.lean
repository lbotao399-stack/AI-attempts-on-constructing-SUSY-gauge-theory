import LiClaim

/-!
# Conjugation, products, positivity and the multiplication action after the L-infinity identification
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

def Functional (T : Theory) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (J : Lp ℂ ∞ μ ≃ₗᵢ[ℂ] S) : Prop :=
  (∀ f : Lp ℂ ∞ μ, (g (J f) : X → ℂ) =ᵐ[μ] f ∧ ‖(J f).val‖ = ‖f‖ ∧
    (∀ B : S, B = J f ↔ (g B : X → ℂ) =ᵐ[μ] f) ∧
    (∀ k : Lp ℂ ∞ μ, J k = star (J f) ↔ (k : X → ℂ) =ᵐ[μ] fun x => conj (f x)) ∧
    (∀ v k : Lp ℂ ∞ μ, J k = J f * J v ↔ (k : X → ℂ) =ᵐ[μ] fun x => f x * v x) ∧
    (∀ c : ℝ, 0 ≤ c → (DominatedState.Interval T (J f).val c ↔
      ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ c)) ∧
    ∀ U, Realization T g μ U → ∀ v w : Lp ℂ 2 μ,
      U w = (J f).val (U v) ↔ (w : X → ℂ) =ᵐ[μ] fun x => f x * v x) ∧
  ∀ f : Lp ℂ ∞ μ, J f = 1 ↔ (f : X → ℂ) =ᵐ[μ] fun _ => 1

def CalculusClaim : Prop :=
  ∀ {T : Theory}, Seed T →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X]
      {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
      (μ : Measure X), AlgebraOf T S → Isometry g → Readout T g μ → Onto T g μ →
      ∃! J, Functional T g μ J

#print axioms SectorLInfinity.Functional
#print axioms SectorLInfinity.CalculusClaim
end SectorLInfinity
