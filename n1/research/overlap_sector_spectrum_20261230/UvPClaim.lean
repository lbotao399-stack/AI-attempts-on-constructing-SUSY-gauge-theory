import HtData

/-!
# Central polynomial coefficients for the two successive thermal limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum SectorHeat
namespace PolynomialHeat
variable {T : Theory}

def TestClaim : Prop :=
  ∀ {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H),
    Seed T → Graded T → AlgebraOf T S → Readout T g μ → Realization T g μ U →
    ∀ E, Projection T E → ∀ A : localPoly T, ∃! Z : S,
      SectorLimit.LiftFor T E A.val Z.val ∧
      coefficient (T := T) U (A.val T.Ω) =ᵐ[μ] g Z

def LimitClaim : Prop :=
  ∀ {T : Theory} {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [Countable I]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (g : S ≃⋆ₐ[ℂ] C(X,ℂ))
    (μ : Measure X) (U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H),
    Seed T → Graded T → AlgebraOf T S → Readout T g μ → Realization T g μ U →
    ∀ E, Projection T E → ∀ (B : T.U.BorelCalculus) (a : ℕ → ℝ), (∀ q, 0 ≤ a q) →
    ∀ (A : I → ℕ → localPoly T) (z : I → ℂ),
    (∀ i, ScalarUV B a (fun q => ((A i q).val T.Ω : T.H)) (z i)) →
    ∃ (Z : I → ℕ → S) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i q, SectorLimit.LiftFor T E (A i q).val (Z i q).val) ∧
      (∀ i, Compared U B a (fun q => g (Z i q)) (z i)) ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun k => g (Z i (σ k)) x) atTop (𝓝 (z i))

#print axioms PolynomialHeat.TestClaim
#print axioms PolynomialHeat.LimitClaim
end PolynomialHeat
