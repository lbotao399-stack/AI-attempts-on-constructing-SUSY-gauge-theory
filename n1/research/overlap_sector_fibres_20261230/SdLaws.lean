import SdClaim

/-!
# The original bounded operators act by scalar multiplication on the standard model
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

open scoped ENNReal

def Scalars (T : Theory) {X Y : Type} [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableSpace Y] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (ν : Measure Y) (π : X → Y)
    (z : S →ₗ[ℂ] Lp ℂ 2 ν) : Prop :=
  (∀ B, z B ∘ π =ᵐ[μ] g B) ∧
  (∀ B, MemLp (z B) ∞ ν) ∧ (∀ B, ∫ y, z B y ∂ν = ⟪(T.Ω : T.H),B.val T.Ω⟫_ℂ) ∧
  (z 1 =ᵐ[ν] (fun _ => 1)) ∧ (∀ B, z (star B) =ᵐ[ν] (fun y => conj (z B y))) ∧
  ∀ A B, z (A * B) =ᵐ[ν] (fun y => z A y * z B y)

def Acts (T : Theory) {Y : Type} [MeasurableSpace Y]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} (ν : Measure Y)
    (z : S →ₗ[ℂ] Lp ℂ 2 ν) (V : Lp ℂ 2 ν →ₗᵢ[ℂ] T.H) : Prop :=
  (∀ v : T.H, Fixed T v ↔ ∃ f, V f = v) ∧
  (∀ f : Lp ℂ 2 ν, f =ᵐ[ν] (fun _ => 1) → V f = (T.Ω : T.H)) ∧
  ∀ B : S, ∀ f h : Lp ℂ 2 ν, h =ᵐ[ν] (fun y => z B y * f y) ↔ V h = B.val (V f)

def TransferClaim : Prop :=
  ∀ {T : Theory} {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Y] {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (μ : Measure X) (ν : Measure Y) (π : X → Y),
    Resolution μ ν π → Readout T g μ → ∀ U, Realization T g μ U →
    ∃! z, Scalars T g μ ν π z ∧
      ∀ W : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ, (∀ f, W f =ᵐ[μ] f ∘ π) →
      Acts T ν z (U.comp W.toLinearIsometry)

#print axioms StandardSpectrum.Scalars
#print axioms StandardSpectrum.Acts
#print axioms StandardSpectrum.TransferClaim
end StandardSpectrum
