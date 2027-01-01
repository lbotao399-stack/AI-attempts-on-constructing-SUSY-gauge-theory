import B7ActualOldDoubledHaarProductMeasure432
import Mathlib.MeasureTheory.Group.Prod

/-! Exact triangular relative-gauge Haar coordinate change. The left/right
field multipliers may depend measurably on the SAME retained tree variables. -/
noncomputable section
namespace B7ActualOldRelativeGaugeFiber
open MeasureTheory
variable {T H:Type*}[MeasurableSpace T][MeasurableSpace H][Group H]
  [MeasurableMul₂ H][MeasurableInv H]

def relativeGaugeEquiv (a b:T→H)(ha:Measurable a)(hb:Measurable b) :
    T×H ≃ᵐ T×H where
  toFun p:=(p.1,a p.1*p.2*b p.1)
  invFun p:=(p.1,(a p.1)⁻¹*p.2*(b p.1)⁻¹)
  left_inv:=by rintro ⟨t,x⟩;simp [mul_assoc]
  right_inv:=by rintro ⟨t,x⟩;simp [mul_assoc]
  measurable_toFun:=measurable_fst.prodMk (((ha.comp measurable_fst).mul measurable_snd).mul (hb.comp measurable_fst))
  measurable_invFun:=measurable_fst.prodMk ((((ha.comp measurable_fst).inv).mul measurable_snd).mul (hb.comp measurable_fst).inv)

theorem relative_gauge_measure (μ:Measure T)(ν:Measure H)
    [SFinite μ][SFinite ν][Measure.IsMulLeftInvariant ν][Measure.IsMulRightInvariant ν]
    (a b:T→H)(ha:Measurable a)(hb:Measurable b):
    MeasurePreserving (relativeGaugeEquiv a b ha hb) (μ.prod ν) (μ.prod ν) := by
  have hM:Measurable (fun p:T×H=>a p.1*p.2*b p.1):=
    ((ha.comp measurable_fst).mul measurable_snd).mul (hb.comp measurable_fst)
  have hL:(∀t: T,Measure.map (fun x:H=>a t*x*b t) ν=ν):=by
    intro t
    exact ((measurePreserving_mul_right ν (b t)).comp (measurePreserving_mul_left ν (a t))).map_eq
  exact (MeasurePreserving.id μ).skew_product hM (Filter.Eventually.of_forall hL)

end B7ActualOldRelativeGaugeFiber
