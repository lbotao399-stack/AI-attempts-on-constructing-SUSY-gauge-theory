import MnuMass
import CptwEnd

/-!
# Recurring finite successes force almost-sure coordinate recovery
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

theorem attempt_limit (x : C.Λ) (s : Finset A) (c : ↥s → ℂ)
    (h : ∀ j : A, ∀ b, Tendsto (cellRow C x j.val b) atTop (𝓝 (r j x b))) (b : T.L × ℂ) :
    Tendsto (attempt C s c x b) atTop (𝓝 (decode (C := C) s c r x b)) := by
  rw [decode_apply]
  exact tendsto_finset_sum _ fun j _ => (h j.val b).const_mul _

theorem batch_to_pointwise (ca : A.Countable) (l : LabelSpaces T) (a : EventTable C r)
    {m : ℕ} {b : Fin m → T.L × ℂ} {z : Fin m → ℂ} {k : ℕ}
    (t : Batch C A b z k) :
    ∀ᵐ x ∂C.μ, ∃ (s : Finset A) (c : ↥s → ℂ), ∀ j,
      ‖decode (C := C) s c r x (b j) - z j‖ ≤ tolerance k + tolerance k := by
  letI := C.prob
  letI := ca.to_subtype
  have lim := ae_all_iff.mpr fun j => cell_row l a j
  let bad := {x | ¬ ∃ (s : Finset A) (c : ↥s → ℂ), ∀ j,
    ‖decode (C := C) s c r x (b j) - z j‖ ≤ tolerance k + tolerance k}
  change C.μ bad = 0
  by_contra ne
  obtain ⟨ε,e,u⟩ := exists_between (pos_iff_ne_zero.mpr ne)
  obtain ⟨I,i,s,c,h⟩ := t ε e
  letI := i
  let fail (q : ℕ) := {x | ¬ ∃ i, ∀ j,
    ‖attempt C (s i) (c i) x (b j) q - z j‖ ≤ tolerance k}
  have sub : bad ≤ᵐ[C.μ] {x | ∀ᶠ q in atTop, x ∈ fail q} := by
    filter_upwards [lim] with x hx
    intro hb
    have all : ∀ i, ∀ᶠ q in atTop, ∃ j,
        tolerance k < ‖attempt C (s i) (c i) x (b j) q - z j‖ := by
      intro i
      have y : ¬ ∀ j, ‖decode (C := C) (s i) (c i) r x (b j) - z j‖ ≤ tolerance k + tolerance k :=
        fun p => hb ⟨s i,c i,p⟩
      obtain ⟨j,w⟩ := not_forall.mp y
      have d := ((attempt_limit x (s i) (c i) hx (b j)).sub_const (z j)).norm
      have lt := lt_trans (lt_add_of_pos_right (tolerance k) (tolerance_pos k)) (lt_of_not_ge w)
      exact (d.eventually (lt_mem_nhds lt)).mono fun _ r => ⟨j,r⟩
    filter_upwards [eventually_all.mpr all] with q hq
    rintro ⟨j,y⟩
    obtain ⟨v,p⟩ := hq j
    exact not_le_of_gt p (y v)
  exact not_le_of_gt u ((measure_mono_ae sub).trans (rare_failures fail h))

#print axioms SourcedLimits.attempt_limit
#print axioms SourcedLimits.batch_to_pointwise
end SourcedLimits
