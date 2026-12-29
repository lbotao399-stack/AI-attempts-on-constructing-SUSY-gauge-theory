import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One parameter avoiding countably many null sections
-/
noncomputable section
open Set MeasureTheory
namespace XuGap

theorem select_positive_parameter {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (F : X → ℝ → ℝ) (hf : Measurable (Function.uncurry F)) {s : Set ℝ}
    (hs : MeasurableSet s)
    (null : ∀ x, volume {u : ℝ | 0 < u ∧ F x u ∈ s} = 0) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, μ i {x | F x u ∈ s} = 0 := by
  let P (x : X) (u : ℝ) := ¬(0 < u ∧ F x u ∈ s)
  have hp : MeasurableSet {z : X × ℝ | P z.1 z.2} :=
    ((measurableSet_Ioi.preimage measurable_snd).inter (hs.preimage hf)).compl
  have each (i : ℕ) : ∀ᵐ u : ℝ, ∀ᵐ x ∂μ i, P x u := by
    refine (Measure.ae_ae_comm hp).mp (.of_forall fun x => ?_)
    rw [ae_iff]
    simpa only [P,not_not] using null x
  have joint : ∀ᵐ u : ℝ, ∀ i, ∀ᵐ x ∂μ i, P x u := ae_all_iff.mpr each
  obtain ⟨u,hu,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi (0:ℝ)) ≠ 0 by simp) (ae_restrict_of_ae joint)
  refine ⟨u,hu,fun i => ?_⟩
  have hpos : 0 < u := hu
  simpa only [P,not_not,hpos,true_and] using ae_iff.mp (h i)

#print axioms XuGap.select_positive_parameter
end XuGap
