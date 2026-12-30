import MnuLower

/-!
# Measurability of a finite observation and extraction of a finite menu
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

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem attempt_event {m : ℕ} (s : Finset A) (c : ↥s → ℂ)
    (q : ℕ) (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ) :
    MeasurableSet {x | ∀ j, ‖attempt C s c x (b j) q - z j‖ ≤ tolerance k} := by
  let Y := countablePartition C.Λ q
  letI : MeasurableSpace Y := ⊤
  let g (D : Y) (j : Fin m) := ∑ i : ↥s, c i * ((C.μ.real D.val)⁻¹ •
    eventValue C D.val i.val.val (b j))
  let S : Set Y := {D | ∀ j, ‖g D j - z j‖ ≤ tolerance k}
  have e : MeasurableSet S := trivial
  exact ((measurable_countablePartitionSet_subtype (α := C.Λ) q ⊤).mono
    ((countableFiltration C.Λ).le q) le_rfl) e

theorem cover_to_batch (l : LabelSpaces T) (a : EventTable C r) (ca : A.Countable)
    {m : ℕ} {b : Fin m → T.L × ℂ} {z : Fin m → ℂ} {k : ℕ}
    {I : Type} [Countable I] (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ)
    (p : ∀ᵐ x ∂C.μ, ∃ i, ∀ j, ‖decode (C := C) (s i) (c i) r x (b j) - z j‖ < tolerance k) :
    Batch C A b z k := by
  classical
  letI := C.prob
  letI := ca.to_subtype
  let good (t : I × ℕ) : Set C.Λ := {x | ∀ q ≥ t.2, ∀ j,
    ‖attempt C (s t.1) (c t.1) x (b j) q - z j‖ ≤ tolerance k}
  have me (t : I × ℕ) : MeasurableSet (good t) := by
    change MeasurableSet {x | ∀ q, ∀ _ : q ≥ t.2, ∀ j,
      ‖attempt C (s t.1) (c t.1) x (b j) q - z j‖ ≤ tolerance k}
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro q
    rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => attempt_event _ _ _ _ _ _
  have cov : ∀ᵐ x ∂C.μ, ∃ t, x ∈ good t := by
    filter_upwards [p,ae_all_iff.mpr (fun j => cell_row l a j)] with x hx lim
    obtain ⟨i,h⟩ := hx
    have u : ∀ᶠ q in atTop, ∀ j, ‖attempt C (s i) (c i) x (b j) q - z j‖ ≤ tolerance k := by
      rw [eventually_all]
      intro j
      exact (((attempt_limit x (s i) (c i) lim (b j)).sub_const (z j)).norm.eventually
        (gt_mem_nhds (h j))).mono fun _ t => le_of_lt t
    obtain ⟨N,v⟩ := eventually_atTop.mp u
    exact ⟨(i,N),v⟩
  intro ε e
  obtain ⟨S,rS⟩ := finite_cover good me cov e
  refine ⟨↥S,inferInstance,fun t => s t.val.1,fun t => c t.val.1,fun N => ?_⟩
  let q := max N (S.sup Prod.snd)
  refine ⟨q,le_max_left _ _,lt_of_le_of_lt (measure_mono ?_) rS⟩
  rintro x hx ⟨i,hi,p⟩
  exact hx ⟨⟨i,hi⟩,p q ((Finset.le_sup (f := Prod.snd) hi).trans (le_max_right _ _))⟩

#print axioms SourcedLimits.attempt_event
#print axioms SourcedLimits.cover_to_batch
end SourcedLimits
