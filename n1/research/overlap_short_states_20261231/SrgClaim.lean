import SrbClaim

/-!
# Independence of finitely many states can be checked from the limiting Gram matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

variable {m n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gram (u : Fin m → H) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ⟪u i,u j⟫_ℂ

def IndependentClaim : Prop :=
  ∀ {m : ℕ} {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : Fin m → H} {v : ℕ → Fin m → E},
    LinearIndependent ℂ u → (∀ i j, Tendsto (fun q => ⟪v q i,v q j⟫_ℂ) atTop (𝓝 ⟪u i,u j⟫_ℂ)) →
    ∀ᶠ q in atTop, LinearIndependent ℂ (v q)

#print axioms ShortSchedule.gram
#print axioms ShortSchedule.IndependentClaim
end ShortSchedule
