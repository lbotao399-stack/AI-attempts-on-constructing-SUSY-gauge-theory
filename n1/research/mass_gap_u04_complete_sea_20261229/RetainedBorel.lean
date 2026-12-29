import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Bounded measurable test coefficients on an arbitrary history
-/

noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℂ}

def Limited (f : Ω → ℂ) := Measurable f ∧ ∃ M : ℝ, ∀ w, ‖f w‖ ≤ M

theorem limited_const (c : ℂ) : Limited (fun _ : Ω => c) :=
  ⟨measurable_const,‖c‖,fun _ => le_rfl⟩

theorem Limited.plus (hf : Limited f) (hg : Limited g) :
    Limited (fun w => f w + g w) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  exact ⟨hf.1.add hg.1,a+b,fun w => (norm_add_le _ _).trans (add_le_add (ha w) (hb w))⟩

theorem Limited.times (hf : Limited f) (hg : Limited g) :
    Limited (fun w => f w * g w) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1,a*b,fun w => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha w) (hb w) (norm_nonneg _) ((norm_nonneg _).trans (ha w))

theorem Limited.conjugate (hf : Limited f) : Limited (fun w => conj (f w)) := by
  obtain ⟨a,ha⟩ := hf.2
  exact ⟨Complex.continuous_conj.measurable.comp hf.1,a,fun w => by
    rw [Complex.norm_conj]
    exact ha w⟩

theorem limited_sum {I : Type} (s : Finset I) (f : Ω → I → ℂ)
    (h : ∀ i, Limited (fun w => f w i)) : Limited (fun w => ∑ i ∈ s, f w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact limited_const _
  | @insert i s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h i).plus ih

theorem limited_pull {Λ : Type} [TopologicalSpace Λ] [CompactSpace Λ]
    [MeasurableSpace Λ] [BorelSpace Λ] {x : Ω → Λ} (hx : Measurable x)
    {F : Λ → ℂ} (h : Continuous F) : Limited (fun w => F (x w)) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable.comp hx,M,fun w => hM (x w) (Set.mem_univ _)⟩

theorem Limited.integrable (hf : Limited f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨a,ha⟩ := hf.2
  exact (integrable_const a).mono' hf.1.aestronglyMeasurable (Filter.Eventually.of_forall ha)

#print axioms XuGap.OriginalMeasure.Occupied.Mass.Limited
#print axioms XuGap.OriginalMeasure.Occupied.Mass.limited_const
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Limited.plus
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Limited.times
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Limited.conjugate
#print axioms XuGap.OriginalMeasure.Occupied.Mass.limited_sum
#print axioms XuGap.OriginalMeasure.Occupied.Mass.limited_pull
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Limited.integrable

end XuGap.OriginalMeasure.Occupied.Mass
