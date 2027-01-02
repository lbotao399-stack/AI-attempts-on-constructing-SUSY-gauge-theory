import ActualIntrinsicTracePhysicalChartJan02
import ActualEmittedLocalAuxiliaryFiberJan02
import ActualIntrinsicEmittedBankReplayJan02

/-! Direct original same signed normalized trace Gaussian and
original reference auxiliary coefficient integral on locally
present intrinsic leaves. No choice of global branch, no
global admission or second vacuum denominator. Actual
complete local per-role numerator remains the source to
bind using the immutable selected trace labels. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I Row Out:Type*}[Fintype I][DecidableEq I][Fintype Row]
  [Fintype Out][LinearOrder Out]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Ext"=>CoeffExt (Out:=Out)
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I Row)
variable (y:ℝ)(β:ℂ)

/-- The actual direct weighted trace basis-read function, assembled
as a single exterior polynomial before integrating the one original
density. All signed products, owner/optional/ratio factors and
actual original factorial belong in 'weight', not a new average. -/
def actualIntrinsicTraceNumeratorJan02
    (weight:(A.used→ℝ)→Finset Out→ℂ)(z:A.used→ℝ):Ext:=
  ∑o:Finset Out,weight z o • actualOutputBasis o

theorem actualIntrinsicTraceNumerator_readJan02
    (weight:(A.used→ℝ)→Finset Out→ℂ)(z:A.used→ℝ)(o:Finset Out):
    actualOutputCoefficient o (actualIntrinsicTraceNumeratorJan02 A weight z)=weight z o:=by
  classical
  unfold actualIntrinsicTraceNumeratorJan02 actualOutputCoefficient
  simp

/-- Same density as direct actualExplicitMasterLocalResolvedIntegral,
already normalized by the exact original complex partition. -/
def actualIntrinsicTraceIntegralJan02
    (weight:(A.used→ℝ)→Finset Out→ℂ):Ext:=
  actualChronologicalGaussianVector (actualHeldLocalPrecision A.w A.rows A.used y) β
    (actualIntrinsicTraceNumeratorJan02 A weight)

theorem actualIntrinsicTraceIntegral_readJan02
    (weight:(A.used→ℝ)→Finset Out→ℂ)(o:Finset Out):
    actualOutputCoefficient o (actualIntrinsicTraceIntegralJan02 A y β weight)=
      ∫z:A.used→ℝ,weight z o * actualComplexDensity
        (actualHeldLocalPrecision A.w A.rows A.used y) β z:=by
  rw [actualIntrinsicTraceIntegralJan02,actualChronologicalGaussianVector_read]
  apply integral_congr_ae
  filter_upwards with z
  rw [actualIntrinsicTraceNumerator_readJan02]
  change _ * weight z o = weight z o * _
  exact mul_comm _ _

/-- Exact local zero-extension under original auxiliary reference
measure. This presence is the genuine local-only component event,
with the complete physical source and true final local test;
no requirement of global outside covering or admission. -/
variable {Aux Label:Type*}[MeasurableSpace Aux]
variable (μ:Measure Aux)
variable (present:Label→Aux→Prop)

def actualIntrinsicLeafReferenceIntegralJan02
    (value:∀l:Label,∀a:Aux,present l a→Ext)(l:Label):Ext:=
  actualCoefficientIntegral μ (fun a=>
    if h:present l a then value l a h else 0)

theorem actualIntrinsicLeafReferenceIntegral_readJan02
    (value:∀l:Label,∀a:Aux,present l a→Ext)(l:Label)(o:Finset Out):
    actualOutputCoefficient o (actualIntrinsicLeafReferenceIntegralJan02 μ present value l)=
      ∫a:Aux,if h:present l a then actualOutputCoefficient o (value l a h) else 0 ∂μ:=by
  rw [actualIntrinsicLeafReferenceIntegralJan02,actualCoefficientIntegral_read]
  apply integral_congr_ae
  filter_upwards with a
  by_cases h:present l a <;> simp [h]

/-- Equality of the literal same auxiliary integral from local
presence and all original resolved trace coordinate reads. The
per-coordinate equality must be supplied by actual same-physical
nested Gaussian replay; it is not a new numerical assumption
on the full emitted log/restore coefficient. -/
theorem actualIntrinsicLeafReferenceReplayJan02
    (present':Label→Aux→Prop)
    (value:∀l:Label,∀a:Aux,present l a→Ext)
    (value':∀l:Label,∀a:Aux,present' l a→Ext)
    (l:Label)(o:Finset Out)
    (hp:∀a,present l a↔present' l a)
    (hv:∀a (h:present l a),
      actualOutputCoefficient o (value l a h)=
        actualOutputCoefficient o (value' l a ((hp a).mp h))):
    actualOutputCoefficient o (actualIntrinsicLeafReferenceIntegralJan02 μ present value l)=
      actualOutputCoefficient o (actualIntrinsicLeafReferenceIntegralJan02 μ present' value' l):=by
  rw [actualIntrinsicLeafReferenceIntegral_readJan02,actualIntrinsicLeafReferenceIntegral_readJan02]
  apply integral_congr_ae
  filter_upwards with a
  by_cases h:present l a
  · rw [dif_pos h,dif_pos ((hp a).mp h),hv a h]
  · rw [dif_neg h,dif_neg (fun h'=>h ((hp a).mpr h'))]

end
end Step17Source.Occupied.Marked
