import PsgClaim
import LatticeDag.Chessboard
import LatticeDag.XiTransfer

/-!
# Schwartz products in the mixture and almost all sectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

def Smear (D : Decomposition T) (v : T.H) (w : ∀ x, (D.F x).H) : Prop :=
  ∃ (k : ℕ) (V : Fin k → T.L) (P : 𝓢(Fin k → E4, ℂ)) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H)
    (Ψ : ∀ x, 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F x).H),
    IsSmearing T V Φ ∧ (∀ᵐ x ∂D.μ, IsSmearing (D.F x).theory V (Ψ x)) ∧
    Φ P = v ∧ ∀ x, Ψ x P = w x

def Pairing (D : Decomposition T) : Prop :=
  ∀ {v z : T.H} {w y : ∀ x, (D.F x).H}, Smear D v w → Smear D z y →
    Integrable (fun x => ⟪w x,y x⟫_ℂ) D.μ ∧
      ∫ x, ⟪w x,y x⟫_ℂ ∂D.μ = ⟪v,z⟫_ℂ

def PairingClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → Averages D →
    (∀ᵐ x ∂D.μ, Fields (D.F x).theory) → Pairing D

def Tubes (D : Decomposition T) : Prop :=
  ∃ G : D.Λ → ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ,
    (∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (G a k V)) ∧
    ∀ k (V : Fin k → T.L) W, Continues T V W → ∀ f : Fin k → Test, TimeOrdered f →
      Integrable (fun a => ∫ x, G a k V (euclid x) * ∏ j, f j (x j)) D.μ ∧
      ∫ a, (∫ x, G a k V (euclid x) * ∏ j, f j (x j)) ∂D.μ =
        ∫ x : Fin k → E4, W (euclid x) * ∏ j, f j (x j)

def TubeClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → T.U.SpectrumIn forwardCone → Averages D →
    (∀ᵐ x ∂D.μ, Fields (D.F x).theory ∧ (D.F x).U.SpectrumIn forwardCone) → Tubes D

def FactsClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P} {z D}, BoundsSplit.Leaves P.R z D →
    BoundsSplit.ScalarTranslation D → AdjointIsReflection E D → PointFunctions P E →
    LatticeDag.FieldNodes.Translations P E → Rotations P E → Derivatives P E →
    ReflectionPositivity P E → ManyFields D → LatticeFacts P E

#print axioms ReconstructedSectors.Smear
#print axioms ReconstructedSectors.Pairing
#print axioms ReconstructedSectors.PairingClaim
#print axioms ReconstructedSectors.Tubes
#print axioms ReconstructedSectors.TubeClaim
#print axioms ReconstructedSectors.FactsClaim
end ReconstructedSectors
