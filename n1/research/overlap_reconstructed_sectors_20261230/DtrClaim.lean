import RowClaim

/-!
# Countable central windows and uniform errors on their measurable subevents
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
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

def liftPair (T : Theory) (n : ℕ) : (T.dim n × ℂ) →ₗ[ℂ] T.L × ℂ :=
  (T.dim n).subtype.prodMap LinearMap.id

def tolerance (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

def LocalTests (C : Central T) (A : Set (Sample T)) {m : ℕ}
    (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ) : Prop :=
  ∃ I : Type, Countable I ∧
    ∃ (E : I → Set C.Λ) (S : I → Finset A) (w : ∀ i, ↥(S i) → ℂ),
      (∀ i, MeasurableSet (E i)) ∧ (∀ᵐ x ∂C.μ, ∃ i, x ∈ E i) ∧
      ∀ i D, MeasurableSet D → D ⊆ E i → ∀ a,
        ‖(∑ j : ↥(S i), w i j * eventValue C D j.val.val (b a)) -
          C.μ.real D • z a‖ ≤ C.μ.real D * tolerance k

def Observable (C : Central T) : Prop :=
  ∃ A : Set (Sample T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∀ n, ∃ (m d : ℕ) (b : Basis (Fin m) ℂ (T.dim n × ℂ)) (u : Basis (Fin d) ℂ (T.dim n)),
      ∀ t k, LocalTests C A (fun a => liftPair T n (b a)) (fun a => u.repr (b a).1 t) k

def ObservableClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → ∀ C : Central T,
    (∃ F, Fibres C F) → (Observable C ↔ FiniteTests C)

#print axioms SourcedLimits.liftPair
#print axioms SourcedLimits.tolerance
#print axioms SourcedLimits.LocalTests
#print axioms SourcedLimits.Observable
#print axioms SourcedLimits.ObservableClaim
end SourcedLimits
