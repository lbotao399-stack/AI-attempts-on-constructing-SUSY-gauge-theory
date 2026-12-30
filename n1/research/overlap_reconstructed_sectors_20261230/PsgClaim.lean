import JctClaim

/-!
# Native sectors on every admissible central measure, with and without charges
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

def family (C : Central T) (F : C.Λ → Sector T) : Decomposition T :=
  { Λ := C.Λ, μ := C.μ, prob := C.prob, F := F }

def PureFibres (C : Central T) (F : C.Λ → Sector T) : Prop :=
  Fibres C F ∧ Averages (family C F) ∧
  ∀ᵐ a ∂C.μ, Locality (F a).theory ∧ Pure (F a).theory ∧ SeparableSpace (F a).H

def SectorClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → LabelRotations T → Fields T → Relativity T → Locality T →
    ∀ C : Central T, ∃ F, PureFibres C F

def ChargeClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → LabelRotations T → Operators T →
    ∀ C : Central T, ∃ F, PureFibres C F ∧ Decomposes (family C F)

def Result (T : Theory) : Prop :=
  Laws T ∧ SeparableSpace T.H ∧ Spectrum T ∧ Nonempty (Central T) ∧
    (∀ C : Central T, ∃ F, PureFibres C F) ∧
    (Charges T → StressCharge T → ∀ C : Central T, ∃ F, PureFibres C F ∧ Decomposes (family C F))

def BuiltClaim : Prop :=
  ∀ S G o, Axioms S G o → ∃ M, Built S G o M ∧ Result M.T

def LatticeClaim : Prop :=
  ∀ (P : Programme) (E : Euclid P), LatticeFacts P E →
    (∀ s : Selection P.R, ∃ M, Built s.S (E.G s) (E.o s) M ∧ Result M.T) ∧
    (Chosen P E → ∀ s, Built s.S (E.G s) (E.o s) (P.limit s) ∧ Result (P.limit s).T)

#print axioms ReconstructedSectors.family
#print axioms ReconstructedSectors.PureFibres
#print axioms ReconstructedSectors.SectorClaim
#print axioms ReconstructedSectors.ChargeClaim
#print axioms ReconstructedSectors.Result
#print axioms ReconstructedSectors.BuiltClaim
#print axioms ReconstructedSectors.LatticeClaim
end ReconstructedSectors
