import ActualChronologicalConnectedFullBank432
import ActualEmittedCrossTraceGaussianJan02

/-! Actual emitted coefficient formation on the original
auxiliary reference measure, after each literal trace
Gaussian. A local selected trace may be absent on some
reference assignments. Compare its exact local presence
event first, then its actual coefficient; never condition
or divide by an event-dependent global probability. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
open Classical
variable {Aux Local Out:Type*}[MeasurableSpace Aux][MeasurableSpace Local]
  [Fintype Out][LinearOrder Out]
variable (μ:Measure Aux)(restrict:Aux→Local)
variable (hrestrict:Measurable restrict)
local notation "Ext"=>CoeffExt (Out:=Out)
variable (present:Local→Prop)
variable (localValue:Local→Ext)

/-- One intrinsic complete trace contribution, zero outside
its genuine local event, entire selected coefficient on
the event. This is not a global fit admission indicator. -/
def actualEmittedIntrinsicTraceValueJan02(z:Local):Ext:=
  if present z then localValue z else 0

/-- The actual original outer-completed coefficient on the
true reference auxiliary law equals its restriction-marginal
integral. Domain includes unused reference labels; they are
integrated, not resampled or set to an arbitrary conditional
value. In particular moving-field likelihood factors remain
inside localValue as actual allocated physical factors. -/
theorem actualEmittedIntrinsicAuxiliaryReadJan02(o:Finset Out)
    (hf:StronglyMeasurable (fun z=>actualOutputCoefficient o
      (actualEmittedIntrinsicTraceValueJan02 present localValue z))):
    actualOutputCoefficient o
      (actualCoefficientIntegral μ
        (fun z=>actualEmittedIntrinsicTraceValueJan02 present localValue (restrict z)))=
    ∫z,actualOutputCoefficient o (actualEmittedIntrinsicTraceValueJan02 present localValue z)
      ∂(Measure.map restrict μ):=by
  rw [actualCoefficientIntegral_read]
  symm
  exact integral_map_of_stronglyMeasurable hrestrict hf

/-- Two different outer completions have the same fixed
physical auxiliary restriction, not necessarily independent
repair-color fields. Actual local presence and actual
already trace-integrated value must agree on that common
restriction. Equality includes absent positions and all
external/output basis coefficients. -/
theorem actualEmittedIntrinsicAuxiliaryReplayJan02
    (present':Local→Prop)(localValue':Local→Ext)
    (he:∀z,present z↔present' z)
    (hV:∀z,present z→localValue z=localValue' z)
    (o:Finset Out):
    actualOutputCoefficient o
      (actualCoefficientIntegral μ
        (fun z=>actualEmittedIntrinsicTraceValueJan02 present localValue (restrict z)))=
    actualOutputCoefficient o
      (actualCoefficientIntegral μ
        (fun z=>actualEmittedIntrinsicTraceValueJan02 present' localValue' (restrict z))):=by
  rw [actualCoefficientIntegral_read,actualCoefficientIntegral_read]
  apply integral_congr_ae
  filter_upwards with z
  unfold actualEmittedIntrinsicTraceValueJan02
  by_cases h:present (restrict z)
  · rw [if_pos h,if_pos ((he _).mp h),hV _ h]
  · rw [if_neg h,if_neg (fun h'=>h ((he _).mpr h'))]

end
end Step17Source.Occupied.Marked
