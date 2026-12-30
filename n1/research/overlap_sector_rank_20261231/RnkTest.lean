import RnkClaim

/-!
# A finite rectangular matrix of free-field evaluations at each dimension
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

abbrev ProbeSpace := Σ x : {Φ : LatticeGap.Smooth // Φ.Free},
  Module.Dual ℂ (LatticeGap.Smooth.Grassmann x.val.size)

def readFree (n : ℕ) (j : ProbeSpace) : Label.dim n →ₗ[ℂ] ℂ :=
  j.2.comp ((j.1.val.eval.comp labels.subtype).comp (Label.dim n).subtype)

def FreeReadings : Prop :=
  ∀ n : ℕ, ∃ (F : freeM.X n →ₗ[ℂ] Label.dim n) (b : Basis (Fin (freeM.d n)) ℂ (freeM.X n))
      (s : Finset ProbeSpace) (c : Fin (freeM.d n) → ↥s → ℂ),
      ∀ i j, ∑ u : ↥s, c i u * readFree n u.val (F (b j)) = if j = i then 1 else 0

def FreeReadingClaim : Prop :=
  (FreeIndependent ↔ FreeReadings) ∧
  ∀ {P : Programme} {E : Euclid P}, Nonempty (Selection P.R) →
    LatticeFacts P E → Chosen P E → FreeLimit P E → P.VacuumEnergyZero →
    ShortDistanceFrame freeM P → (FieldEquations P E ↔ FreeReadings)

#print axioms SourcedLimits.ProbeSpace
#print axioms SourcedLimits.readFree
#print axioms SourcedLimits.FreeReadings
#print axioms SourcedLimits.FreeReadingClaim
end SourcedLimits
