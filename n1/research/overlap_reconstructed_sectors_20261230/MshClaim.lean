import RawClaim
import CutClaim

/-!
# Nine ordered-data conditions with no separate mesh translation hypothesis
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

structure OrderedData (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : LatticeGap.Xi.Auxiliary P) (o : Ordered.Fields P) : Prop where
  grid : Grid D
  renorm : OneMap.Renorm X D
  contact : Ordered.Contact D o
  filled : Ordered.FilledCellsO (o.notes D)
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  mass : Ordered.MassComparisonO o.R o.z (o.notes D)
  turns : WordRotationO P o.R (fun s => (op s).ops)
  kernel : OrderedKernel P

def Uncharged {P : Programme} (op : Selection P.R → Moves) (G : Selection P.R → Points)
    (s : Selection P.R) (M : Mixture) : Prop :=
  Built s.S (G s) (op s).ops M ∧ Laws M.T ∧ Spectrum M.T ∧ FieldInjective M.T ∧
    Nonempty (Central M.T) ∧ ∀ C : Central M.T, ∃ F, Selected s M C F ∧
      ∀ H, Fibres C H → ∀ᵐ x ∂C.μ, ∃! U, Matches (F x) (H x) U

def OrderedDataClaim : Prop :=
  ∀ {P : Programme} {op D X o}, OrderedData P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      (∀ G', Recognized P op o G' → ∀ s k (V : Fin k → Label) {x : Fin k → E4},
        Function.Injective x → G s k x V = G' s k x V) ∧
      let E := euclidean (P := P) op G
      PointTests P E → LatticeFacts P E ∧ FreeLimit P E ∧
        (∀ s, ∃ M, Uncharged (P := P) op G s M) ∧
        ∀ s M, Built s.S (G s) (op s).ops M → Dynamics M.T →
          ∀ C : Central M.T, FiniteTests C →
            StrongLimit s M C ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms ReconstructedSectors.OrderedData
#print axioms ReconstructedSectors.Uncharged
#print axioms ReconstructedSectors.OrderedDataClaim
end ReconstructedSectors
