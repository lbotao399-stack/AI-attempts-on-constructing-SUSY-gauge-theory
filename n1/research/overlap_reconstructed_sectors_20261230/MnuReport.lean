import MnuClaim

/-!
# Finite sums over rejected atoms with no division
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
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

def reject (C : Central T) {A : Set (Sample T)} {m : ℕ}
    (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ)
    {I : Type} (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ) (D : Set C.Λ) : Prop :=
  ¬ ∃ i, ∀ a, ‖(∑ j : ↥(s i), c i j * eventValue C D j.val.val (b a)) -
    C.μ.real D • z a‖ ≤ C.μ.real D * tolerance k

def failedMass {X : Type} [MeasurableSpace X] [CountablyGenerated X] (μ : Measure X)
    (q : ℕ) (p : Set X → Prop) : ℝ≥0∞ := by
  classical
  exact ∑ D ∈ (finite_countablePartition X q).toFinset.filter p, μ D

def Report (C : Central T) (A : Set (Sample T)) {m : ℕ}
    (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (I : Type) (_ : Finite I) (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ),
    ∀ N, ∃ q ≥ N, failedMass C.μ q (reject C b z k s c) < ε

def ReportTests (C : Central T) : Prop :=
  ∃ A : Set (Sample T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∀ n, ∃ (m d : ℕ) (b : Basis (Fin m) ℂ (T.dim n × ℂ)) (u : Basis (Fin d) ℂ (T.dim n)),
      ∀ t k, Report C A (fun a => liftPair T n (b a)) (fun a => u.repr (b a).1 t) k

def ReportClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → ∀ C : Central T, ∀ F, Fibres C F →
    (ReportTests C ↔ BatchTests C) ∧ (ReportTests C ↔ ∀ᵐ x ∂C.μ, NoNumber (F x).theory)

#print axioms SourcedLimits.reject
#print axioms SourcedLimits.failedMass
#print axioms SourcedLimits.Report
#print axioms SourcedLimits.ReportTests
#print axioms SourcedLimits.ReportClaim
end SourcedLimits
