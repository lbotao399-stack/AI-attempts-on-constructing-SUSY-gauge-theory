import ActualOldNativeRelativePauliHaar432
/-! Exact BARE product Haar after the actual relative compact
one-link Pauli chart, for any fixed finite physical link roster and
fixed replica links q. No factorization of interacting weights. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {I:Type}[Fintype I]
def actualOldNativeRelativeProductHemisphere432(q:I→SU2):Set (I→SU2):=
  Set.univ.pi (fun e=>actualOldNativeRelativeHemisphere432 (q e))
def actualOldNativeRelativeProductPauliLog432(q U:I→SU2):I→Fin 3→ℝ:=
  fun e=>actualOldNativeRelativePauliLog432 (q e) (U e)
theorem actualOldNativeRelativeProductPauliLogMeasurable432(q:I→SU2):
    Measurable (actualOldNativeRelativeProductPauliLog432 q):=by
  apply measurable_pi_iff.mpr
  intro e
  exact (actualOldNativePauliLogMeasurable432.comp (measurable_mul_const (q e)⁻¹)).comp (measurable_pi_apply e)
theorem actualOldNativeRelativeProductHaarDensity432(q:I→SU2):
    Measure.map (actualOldNativeRelativeProductPauliLog432 q)
      ((Measure.pi (fun _:I=>XuGap.ActualSU2HaarU01.haar)).restrict
        (actualOldNativeRelativeProductHemisphere432 q))=
      Measure.pi (fun _:I=>(volume.restrict lieOpenBall).withDensity pauliHaarDensity):=by
  unfold actualOldNativeRelativeProductHemisphere432
  rw [Measure.restrict_pi_pi]
  haveI hFin : ∀ e:I,IsFiniteMeasure
      ((XuGap.ActualSU2HaarU01.haar.restrict (actualOldNativeRelativeHemisphere432 (q e))).map
        (actualOldNativeRelativePauliLog432 (q e))):=fun _=>inferInstance
  unfold actualOldNativeRelativeProductPauliLog432
  rw [Measure.pi_map_pi (f:=fun e=>actualOldNativeRelativePauliLog432 (q e))
    (fun e=>(actualOldNativePauliLogMeasurable432.comp
    (measurable_mul_const (q e)⁻¹)).aemeasurable)]
  exact congrArg Measure.pi (funext fun e=>actualOldNativeRelativeHaarDensity432 (q e))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeProductHaarDensity432
