import ActualWordFlow
import CanonicalCompletion

/-!
# Canonical SYM source-facing OS translation reconstruction

The only analytic translation bundle is `TranslationRegularity`: its kernel is
fixed to the explicitly evaluated actual reflected hierarchy. Positivity is the
separate Step18 input. The Hilbert space is exactly `Canonical.completion`.
-/
set_option autoImplicit false
noncomputable section
namespace Step19Prep.Canonical
open Step18.Canonical
open scoped NNReal Topology InnerProductSpace

/-- Earlier-source translation/regularity obligations on the exact physical
reflected hierarchy, with no freely chosen kernel or time action. -/
abbrev TranslationRegularity (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) :=
  Actual.CorrelationInput axis u (halfGram S P R axis u)

variable (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ)
    (hpos : YM.Analysis.NNKernel (halfGram S P R axis u))
    (hreg : TranslationRegularity S P R axis u)

/-- The bounded Step19(a) consumer, on the actual Step18 reconstructed space. -/
theorem source_translation_flow :
    Nonempty (Paper.CanonicalOS.TranslationFlow
      (completion S P R axis u hpos) hreg.translations) :=
  Actual.realize (completion S P R axis u hpos) hreg

/-- The same normalized physical vacuum is fixed by both translation actions.
The flow record also supplies contraction, positive selfadjoint time operators,
strong continuity, the transverse inverse and norm preservation, and commutation.
This theorem does not construct an unbounded generator. -/
theorem normalized_source_translation_flow (hunit : S 0 Fin.elim0 emptyTest = 1) :
    ∃ F : Paper.CanonicalOS.TranslationFlow
        (completion S P R axis u hpos) hreg.translations,
      ‖vacuum S P R axis u hpos‖ = 1 ∧
      (∀ t, F.E t (vacuum S P R axis u hpos) = vacuum S P R axis u hpos) ∧
      (∀ v, F.U v (vacuum S P R axis u hpos) = vacuum S P R axis u hpos) := by
  obtain ⟨F⟩ := source_translation_flow S P R axis u hpos hreg
  refine ⟨F, vacuum_norm S P R axis u hpos hunit, ?_, ?_⟩
  · intro t
    exact Paper.CanonicalOS.vacuum_time_fixed _ _ F (emptyHalfWord axis u)
      (Actual.empty_timeShift axis u) t
  · intro v
    exact Paper.CanonicalOS.vacuum_space_fixed _ _ F (emptyHalfWord axis u)
      (Actual.empty_spaceShift axis u) v

end Step19Prep.Canonical
