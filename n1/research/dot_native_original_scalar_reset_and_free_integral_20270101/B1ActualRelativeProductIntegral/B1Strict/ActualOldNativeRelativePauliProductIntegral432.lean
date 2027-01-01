import ActualOldNativeRelativePauliHaarProduct432
import ActualOldNativeHeldRawBorel432
/-! Exact finite bare restricted Haar integral in actual relative
Pauli coordinates, with original physical exp reconstruction,
for arbitrary measurable strongly valued physical integrand. No
interaction factorization or enlarged support claimed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {I:Type}[Fintype I]
def actualOldNativeRelativeProductExp432(q:I→SU2)(z:I→Fin 3→ℝ):I→SU2:=
  fun e=>actualFrameExpGroup (z e)*q e
theorem actualOldNativeRelativeProductExpMeasurable432(q:I→SU2):
    Measurable (actualOldNativeRelativeProductExp432 q):=by
  apply measurable_pi_iff.mpr
  intro e
  exact ((actualOldNativeHeldExpGroupBorel432.comp (measurable_pi_apply e)).mul measurable_const)
theorem actualOldNativeRelativeProductHemisphereMeasurable432(q:I→SU2):
    MeasurableSet (actualOldNativeRelativeProductHemisphere432 q):=by
  unfold actualOldNativeRelativeProductHemisphere432
  apply MeasurableSet.pi countable_univ
  intro e _
  exact (measurable_mul_const (q e)⁻¹) actualOldNativePauliHemisphereMeasurable432
theorem actualOldNativeRelativeProductRecover432(q U:I→SU2)
    (hu:U∈actualOldNativeRelativeProductHemisphere432 q):
    actualOldNativeRelativeProductExp432 q (actualOldNativeRelativeProductPauliLog432 q U)=U:=by
  funext e
  exact actualOldNativeRelativePauliExpLog432 (q e) (U e) (hu e (mem_univ e))
theorem actualOldNativeRelativeProductIntegral432 {E:Type}
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (q:I→SU2)(F:(I→SU2)→E)(hF:StronglyMeasurable F):
    (∫ U,F U ∂((Measure.pi fun _:I=>XuGap.ActualSU2HaarU01.haar).restrict
      (actualOldNativeRelativeProductHemisphere432 q))) =
    ∫ z,F (actualOldNativeRelativeProductExp432 q z) ∂
      (Measure.pi fun _:I=>(volume.restrict lieOpenBall).withDensity pauliHaarDensity):=by
  rw [←actualOldNativeRelativeProductHaarDensity432 q]
  change _ = ∫ z,(F ∘ actualOldNativeRelativeProductExp432 q) z ∂_
  rw [integral_map_of_stronglyMeasurable (actualOldNativeRelativeProductPauliLogMeasurable432 q)
    (hF.comp_measurable (actualOldNativeRelativeProductExpMeasurable432 q))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (actualOldNativeRelativeProductHemisphereMeasurable432 q)] with U hu
  change F U = F (actualOldNativeRelativeProductExp432 q (actualOldNativeRelativeProductPauliLog432 q U))
  rw [actualOldNativeRelativeProductRecover432 q U hu]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeProductIntegral432
