import CptwClaim

/-!
# Arbitrarily late finite experiments with a fixed finite menu per error budget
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

def attempt (C : Central T) {A : Set (Sample T)} (s : Finset A) (c : ↥s → ℂ)
    (x : C.Λ) (b : T.L × ℂ) (q : ℕ) : ℂ :=
  ∑ j : ↥s, c j * cellRow C x j.val.val b q

def Batch (C : Central T) (A : Set (Sample T)) {m : ℕ}
    (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (I : Type) (_ : Finite I) (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ),
    ∀ N, ∃ q ≥ N, C.μ {x | ¬ ∃ i, ∀ a,
      ‖attempt C (s i) (c i) x (b a) q - z a‖ ≤ tolerance k} < ε

def BatchTests (C : Central T) : Prop :=
  ∃ A : Set (Sample T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∀ n, ∃ (m d : ℕ) (b : Basis (Fin m) ℂ (T.dim n × ℂ)) (u : Basis (Fin d) ℂ (T.dim n)),
      ∀ t k, Batch C A (fun a => liftPair T n (b a)) (fun a => u.repr (b a).1 t) k

def BatchClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → ∀ C : Central T, (∃ F, Fibres C F) →
    (BatchTests C ↔ GridTests C) ∧ (BatchTests C ↔ FiniteTests C)

#print axioms SourcedLimits.attempt
#print axioms SourcedLimits.Batch
#print axioms SourcedLimits.BatchTests
#print axioms SourcedLimits.BatchClaim
end SourcedLimits
