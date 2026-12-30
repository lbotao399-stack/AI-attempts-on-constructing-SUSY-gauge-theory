import OsGeneratorClaim

/-!
# Arbitrary powers and uniqueness on the smooth-vector domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def PowersClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ℝ → H ≃ₗᵢ[ℂ] H} {J : Module.End ℂ (regularVectors V)},
    Generates V J → ∀ n : ℕ, ∀ v : regularVectors V, ∀ s : ℝ,
      iteratedDeriv n (fun t => V t v) s = Complex.I ^ n • V s ((J^n) v)

def UniqueGeneratorClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ℝ → H ≃ₗᵢ[ℂ] H} {J K : Module.End ℂ (regularVectors V)},
    Generates V J → Generates V K → J = K

#print axioms OsReflection.PowersClaim
#print axioms OsReflection.UniqueGeneratorClaim
end OsReflection
