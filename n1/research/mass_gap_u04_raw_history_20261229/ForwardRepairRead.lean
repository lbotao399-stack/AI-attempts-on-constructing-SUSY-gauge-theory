import XuGap.ForwardRepair

/-!
# Integration on the complete repair law recovers the native signed read
-/

noncomputable section
open MeasureTheory
open XuGap.ActualSU2HaarU01 (SU2 haar)
open XuGap.ActualRepairInstructionJoint948
namespace XuGap.Forward

theorem table_prod {I Y : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace Y] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) [IsProbabilityMeasure (table w)]
    (μ : Measure Y) [IsProbabilityMeasure μ] {F : I × Y → ℂ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ M) :
    (∫ z, F z ∂(table w).prod μ) =
      ∑ i, (∫ y, F (i,y) ∂μ) * (w i : ℂ) := by
  rw [integral_prod _ (bounded_integral _ hf hb)]
  exact table_integral _ hw _

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
variable {A G X : Type} [Fintype A] [DecidableEq A] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Nonempty G]

theorem auxiliary_integral (hl : ∀ c, 2 ≤ len c)
    {F : Repair len A G X → ℂ} {M : ℝ} (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ M) :
    (∫ z, F z ∂auxiliaryLaw len A G X) =
      repairAuxRead len (fun q m g t => F (q,m,g,t)) := by
  haveI := frame_probability X
  haveI := colour_probability len hl
  haveI := mark_probability A G
  rw [auxiliaryLaw,table_prod _ (colour_positive len) _ hf hb,repairAuxRead]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : Measurable (fun z => F (q,z)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [table_prod _ (mark_positive A G) _ hq (fun z => hb (q,z)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : Measurable (fun z => F (q,m,z)) := hq.comp (measurable_const.prodMk measurable_id)
  have hi := bounded_integral (frames X) hm (fun z => hb (q,m,z))
  unfold frames at hi ⊢
  rw [integral_prod _ hi,mul_right_comm]

#print axioms XuGap.Forward.table_prod
#print axioms XuGap.Forward.auxiliary_integral

end XuGap.Forward
