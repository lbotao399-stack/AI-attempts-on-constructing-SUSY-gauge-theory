import PsgClaim

/-!
# Uniqueness over a prescribed central projection measure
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

def pkt (F : Sector T) (X : Combo T) : F.H := vec F X

def Matches (F G : Sector T) (U : F.H ≃ₗᵢ[ℂ] G.H) : Prop :=
  (∀ X : Combo T, U (pkt F X) = pkt G X) ∧ U F.Ω = G.Ω ∧
  (∀ x v, U (F.U.trans x v) = G.U.trans x (U v)) ∧
  (∀ A v, U (F.U.lor A v) = G.U.lor A (U v)) ∧
  (∀ v, U v ∈ G.U.smooth ↔ v ∈ F.U.smooth) ∧
  ∀ (v : F.U.smooth) (w : G.U.smooth), U v = w →
    (∀ V t, U (F.field V t v) = G.field V t w) ∧
    (∀ μ, U (F.U.P μ v) = G.U.P μ w) ∧
    (∀ k, U (F.U.energy k v) = G.U.energy k w) ∧
    (Charges F.theory → Charges G.theory →
      ∀ α, U (F.Q α v) = G.Q α w ∧ U (F.Qb α v) = G.Qb α w)

def TwinsClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → ∀ {C : Central T} {F G : C.Λ → Sector T},
    Fibres C F → Fibres C G →
    ∀ᵐ x ∂C.μ, (∀ l, vev (F x).theory l = vev (G x).theory l) ∧
      (∃! U, Matches (F x) (G x) U) ∧ (NoNumber (F x).theory ↔ NoNumber (G x).theory)

#print axioms ReconstructedSectors.pkt
#print axioms ReconstructedSectors.Matches
#print axioms ReconstructedSectors.TwinsClaim
end ReconstructedSectors
