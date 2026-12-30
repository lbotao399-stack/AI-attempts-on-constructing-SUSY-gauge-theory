import OsSpinClaim

/-!
# Finite rotation orbits, Haar smears and representability in the original cone domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def FiniteShifts (f : C(rotations,ℂ)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → C(rotations,ℂ)) (a : rotations → I → ℂ),
    ∀ k g, f (k*g) = ∑ i, a k i * F i g

def FiniteOrbit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : rotations →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k => W k v)))

def spinAverage [MeasurableSpace rotations] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (μ : Measure rotations)
    (W : rotations →* (H ≃ₗᵢ[ℂ] H)) (f : C(rotations,ℂ)) (v : H) : H :=
  ∫ k, f k • W k v ∂μ

def IntegralLabels [MeasurableSpace rotations] {L : Type} {R : Alphabet L}
    {M : Motion R} {h : List L → ℂ} (μ : Measure rotations) (k : SpinWords M h) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ w : Word R, InCone c w → ∀ f : C(rotations,ℂ), FiniteShifts f →
    ∃ v : Word R →₀ ℂ, (∀ y ∈ v.support, InCone c y) ∧
      ∀ u : Word R, form (kernel R h) (atom u) v =
        ∫ A, f A * form (kernel R h) (atom u) (k.rotate A (atom w)) ∂μ

def ApproximationClaim : Prop :=
  Dense {f : C(rotations,ℂ) | FiniteShifts f}

def OrbitClaim : Prop :=
  ∀ [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations)
    [μ.IsHaarMeasure] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : rotations →* (H ≃ₗᵢ[ℂ] H)), (∀ v, Continuous (fun k => W k v)) →
      ∀ (f : C(rotations,ℂ)), FiniteShifts f → ∀ v, FiniteOrbit W (spinAverage μ W f v)

def FiniteClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : rotations →* (H ≃ₗᵢ[ℂ] H)), (∀ v, Continuous (fun k => W k v)) →
      Dense {v : H | FiniteOrbit W v}

def ConeFiniteClaim : Prop :=
  ∀ [MeasurableSpace rotations] [BorelSpace rotations] (μ : Measure rotations)
    [μ.IsHaarMeasure] {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}
    {S : Space (Word R)} {P U W} {k : SpinWords M h},
    Realizes (kernel R h) S → Represents M S P U → Spins k S P U W → IntegralLabels μ k →
    ∀ c : ℝ, 0 < c →
    letI := S.normed
    letI := S.inner
    Dense {v : S.H | v ∈ coneSpace S c ∧ FiniteOrbit W v}

#print axioms OsReflection.FiniteShifts
#print axioms OsReflection.FiniteOrbit
#print axioms OsReflection.spinAverage
#print axioms OsReflection.IntegralLabels
#print axioms OsReflection.ApproximationClaim
#print axioms OsReflection.OrbitClaim
#print axioms OsReflection.FiniteClaim
#print axioms OsReflection.ConeFiniteClaim
end OsReflection
