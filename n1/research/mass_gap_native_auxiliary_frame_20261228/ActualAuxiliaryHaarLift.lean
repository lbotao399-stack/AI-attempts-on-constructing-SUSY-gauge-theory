import Mathlib
namespace XuGap.ActualAuxiliaryHaarLift
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {E G:Type*} [Fintype E] [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- Finite product Haar law under genuine left/right chart frame
changes at each edge of a nonwinding lifted support. -/
theorem haar_frame_change (μ:Measure G) [IsProbabilityMeasure μ]
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (g h:E→G) :
    MeasurePreserving (fun u:E→G=>fun e:E=>g e*u e*(h e)⁻¹)
      (Measure.pi (fun _:E=>μ)) (Measure.pi (fun _:E=>μ)) := by
  exact measurePreserving_pi _ _ (fun e=>(measurePreserving_mul_right μ (h e)⁻¹).comp (measurePreserving_mul_left μ (g e)))

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
omit [CompleteSpace V] in
theorem haar_frame_integral (μ:Measure G) [IsProbabilityMeasure μ]
    [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (g h:E→G) (F:(E→G)→V) (hF:AEStronglyMeasurable F (Measure.pi (fun _:E=>μ))) :
    (∫ u,F (fun e=>g e*u e*(h e)⁻¹) ∂Measure.pi (fun _:E=>μ))=
      ∫ u,F u ∂Measure.pi (fun _:E=>μ) := by
  have hp:=haar_frame_change μ g h
  rw [←hp.map_eq] at hF
  have he := (integral_map hp.measurable.aemeasurable hF).symm
  rw [hp.map_eq] at he
  exact he

#print axioms haar_frame_change
#print axioms haar_frame_integral
end
end XuGap.ActualAuxiliaryHaarLift
