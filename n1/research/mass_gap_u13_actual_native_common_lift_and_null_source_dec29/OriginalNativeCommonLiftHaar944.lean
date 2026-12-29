import XuGap.OriginalNativeBondCovariance944
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi

/-! Actual common local chart change of the original SU2 link Haar
measure. Right invariance from uniqueness of the SAME probability
left Haar. Every original physical link on the injective roster
appears once. No statement about independent interacting fields. -/
namespace XuGap
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Config Link linkMeasure gaugeHaar)
noncomputable section

theorem originalNativeRightHaar944:
    Measure.IsMulRightInvariant gaugeHaar:=by
  constructor
  intro g
  let ν:=Measure.map (fun u:SU2=>u*g) gaugeHaar
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  letI:Measure.IsMulLeftInvariant ν:=by
    constructor
    intro a
    unfold ν
    rw [Measure.map_map (measurable_const_mul a) (measurable_mul_const g)]
    have he:(fun u:SU2=>a*(u*g))=(fun u=>(a*u)*g):=by funext u;rw [mul_assoc]
    rw [show (a*·) ∘ (fun u:SU2=>u*g) = (fun u=>a*(u*g)) from rfl,he,
      show (fun u:SU2=>(a*u)*g)=(fun u:SU2=>u*g) ∘ (fun u:SU2=>a*u) from rfl,
      ←Measure.map_map (measurable_mul_const g) (measurable_const_mul a),
      map_mul_left_eq_self]
  exact XuGap.ActualSU2HaarU01.haar_unique ν

theorem originalNativeEndpointHaar944 (a b:SU2):
    MeasurePreserving (fun v:SU2=>a*v*b⁻¹) gaugeHaar gaugeHaar:=by
  letI:=originalNativeRightHaar944
  exact (measurePreserving_mul_right gaugeHaar b⁻¹).comp (measurePreserving_mul_left gaugeHaar a)

theorem originalNativeCommonLiftRosterHaar944 {ι:Type} [Fintype ι] (g h:ι→SU2):
    MeasurePreserving (fun U:ι→SU2=>fun i=>g i*U i*(h i)⁻¹)
      (Measure.pi fun _ :ι=>gaugeHaar) (Measure.pi fun _ :ι=>gaugeHaar):=
  measurePreserving_pi _ _ (fun i=>originalNativeEndpointHaar944 (g i) (h i))

#print axioms originalNativeRightHaar944
#print axioms originalNativeEndpointHaar944
#print axioms originalNativeCommonLiftRosterHaar944
end
end XuGap
