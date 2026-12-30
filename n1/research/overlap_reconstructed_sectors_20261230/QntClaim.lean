import MshClaim
import SupClaim
import LatticeDag.Root
import LatticeDag.Split.Ring.Scalar
import LatticeDag.Split.Fields.PLocal
import LatticeDag.Split.Ring.FreeModel

/-!
# Lower inputs for the selected limit from the free model, total variations and twisted pair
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

open LatticeGap.Xi LatticeDag.Xi

structure VariationData (P : Programme) : Prop where
  scale : LatticeDag.Charges.ChargeScale P
  algebra : LatticeDag.Charges.LabelAlgebra P
  spin : LatticeDag.Charges.ChargeSpin P
  chiral : LatticeDag.Charges.ChiralLabels P
  currents : LatticeDag.Charges.CurrentVariations P
  reflected : LatticeDag.Charges.Reflection P
  decay : LatticeDag.Charges.PowerDecay P
  logarithm : LatticeDag.Charges.LogLower P
  star : ∀ s, EnergyZero (P.limit s).T → ∀ α V,
    (P.limit s).T.star ((P.limit s).T.δ α V) = (P.limit s).T.δb α ((P.limit s).T.star ((P.limit s).T.par V))
  total : ∀ s, EnergyZero (P.limit s).T → ∀ α (l : List ((P.limit s).T.L × Test)),
    (∀ p ∈ l, HasCompactSupport p.2) →
      varied ((P.limit s).T.δ α) (vev (P.limit s).T) [] l = 0 ∧
      varied ((P.limit s).T.δb α) (vev (P.limit s).T) [] l = 0

def Compatible (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∀ q, Charges (chargedTheory (P.limit s).T q) → q = ((P.limit s).T.Q,(P.limit s).T.Qb)

structure RingData (P : Programme) (E : Euclid P) (X : Auxiliary P) (n : FieldNodes.Names) : Prop where
  frame : RingSplit.ShortDistanceFrame RingSplit.FreeModel.freeM P
  square : Ring.SquareNotClosed P
  charge : RingSplit.LatticeCharge X E n
  bound : RingSplit.ExpansionBound P

structure PeriodicData (P : Programme) (E : Euclid P) (X : Auxiliary P) : Prop where
  pair : LatticeDag.Xi.TwistedPair X
  estimate : PeriodicEstimate X
  null : LatticeDag.Xi.NullInP X
  same : LatticeDag.Xi.SameExpansion X
  derivative : ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T →
    StrictMono q → StrictMono e → LatticeDag.Xi.Converges X s q e →
      ∀ (a b : Word Label) (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (a ++ (V,f) :: b)) →
        Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (a ++ ((E.o s).der μ V,f) :: b) +
          X.corr (s.p (q i)) (s.c (e N)) (a ++ (V,partialT μ f) :: b)

structure PhysicalData (P : Programme) (E : Euclid P) (X : Auxiliary P) (o : Ordered.Fields P)
    (n : FieldNodes.Names) : Prop where
  chosen : Chosen P E
  named : Named P n
  compatible : Compatible P
  labels : VariationData P
  ring : RingData P E X n
  periodic : PeriodicData P E X
  plus : LatticeDag.Xi.PlusName n
  ward : Ordered.EuclideanWardO P o.R

def DynamicsClaim : Prop :=
  ∀ {P : Programme} {op D X o}, OrderedData P op D X o →
    ∀ {G}, Recognized P op o G →
    let E := euclidean (P := P) op G
    LatticeFacts P E → ∀ {n}, PhysicalData P E X o n →
      ∀ s, EnergyZero (P.limit s).T → StressCharge (P.limit s).T → Dynamics (P.limit s).T

def ProjectedClaim : Prop :=
  ∀ {P : Programme} {op D X o}, OrderedData P op D X o →
    Nonempty (Selection P.R) ∧
    ∃ G, Recognized P op o G ∧
      let E := euclidean (P := P) op G
      PointTests P E → ∀ {n}, PhysicalData P E X o n →
        ∀ s, EnergyZero (P.limit s).T → StressCharge (P.limit s).T → ∀ C : Central (P.limit s).T, FiniteTests C →
          StrongLimit s (P.limit s) C ∧ LatticeGap.Existence ∧ LatticeGap.Final

#print axioms ReconstructedSectors.VariationData
#print axioms ReconstructedSectors.Compatible
#print axioms ReconstructedSectors.RingData
#print axioms ReconstructedSectors.PeriodicData
#print axioms ReconstructedSectors.PhysicalData
#print axioms ReconstructedSectors.DynamicsClaim
#print axioms ReconstructedSectors.ProjectedClaim
end ReconstructedSectors
