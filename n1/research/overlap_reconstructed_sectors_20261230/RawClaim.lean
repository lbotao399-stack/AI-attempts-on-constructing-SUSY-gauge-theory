import SelClaim
import LatticeDag.FreeLevel
import LatticeDag.Split.Descend
import LatticeDag.Split.Smooth
import LatticeDag.Split.Fields.Glue3

/-!
# The ordered data needed for a pure Wightman limit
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

variable {P : Programme}

def euclidean (op : Selection P.R → Moves) (G : Selection P.R → Points) : Euclid P :=
  ⟨fun s => (op s).ops,G⟩

structure Large (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : LatticeGap.Xi.Auxiliary P) (o : Ordered.Fields P) : Prop where
  grid : Grid D
  renorm : OneMap.Renorm X D
  contact : Ordered.Contact D o
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  mesh : LatticeTranslation P.R
  turns : WordRotationO P o.R (fun s => (op s).ops)
  kernel : OrderedKernel P

def Recognized (P : Programme) (op : Selection P.R → Moves) (o : Ordered.Fields P)
    (G : Selection P.R → Points) : Prop :=
  Ordered.SeparatedWordsO P o.R (euclidean (P := P) op G) ∧
    SmoothPoints (P := P) (euclidean (P := P) op G)

def PointTests (P : Programme) (E : Euclid P) : Prop :=
  RotationsOnLabels E ∧ Derivatives P E ∧ FreeLimitLevel P E

def ReductionClaim : Prop :=
  ∀ {P : Programme} {op D X o}, Large P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      (∀ G', Recognized P op o G' → ∀ s k (V : Fin k → Label) {x : Fin k → E4},
        Function.Injective x → G s k x V = G' s k x V) ∧
      let E := euclidean (P := P) op G
      PointTests P E → LatticeFacts P E ∧ FreeLimit P E

def LimitClaim : Prop :=
  ∀ {P : Programme} {op D X o}, Large P op D X o →
    (∀ G, Recognized P op o G → PointTests P (euclidean (P := P) op G)) →
      (∃ s : Selection P.R, ∃ v, IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
        ∀ᵐ x ∂v.μ, PureWightman (v.T x)) ∧
      ∀ s : Selection P.R, ∃ v, IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
        ∀ᵐ x ∂v.μ, PureWightman (v.T x)

#print axioms ReconstructedSectors.euclidean
#print axioms ReconstructedSectors.Large
#print axioms ReconstructedSectors.Recognized
#print axioms ReconstructedSectors.PointTests
#print axioms ReconstructedSectors.ReductionClaim
#print axioms ReconstructedSectors.LimitClaim
end ReconstructedSectors
