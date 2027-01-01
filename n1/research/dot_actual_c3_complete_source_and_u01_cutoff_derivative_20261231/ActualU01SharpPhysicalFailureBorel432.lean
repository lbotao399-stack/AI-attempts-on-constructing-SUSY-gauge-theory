import ActualU01SharpCutoffPhysicalDerivative432
import XuGap.ActualU1GaugeContinuityU01

/-! Literal original physical raw failed-face Borel tests
and exact finite failed-count partition. Supply hFace and
hPart of the same original U01 sharp connected interpolation,
with no independent measurability assumption on the actual
plaquette test. No derivative of U or the threshold.
Source-only. -/
namespace XuGap
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup ActualU1GaugeContinuityU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Actual original physical chord squared and its real sqrt
continuous on every real native full gauge field, no
admission/cutoff needed for this true local test. -/
theorem actualOldSharpPhysicalChordContinuous432(p:OldPlaquetteIndex n):
    Continuous (fun U:Config n=>Real.sqrt
      (actualChordSquared (plaquette U p.1 p.2.1 p.2.2))):=by
  unfold actualChordSquared
  exact Real.continuous_sqrt.comp (continuous_const.sub
    (traceReal_continuous.comp (plaquette_continuous p.1 p.2.1 p.2.2)))

/-- True sorted positive original failed face is a Borel
event. Nonpositive labels are exact empty event. Strict
inequality is literal original threshold, no smoothing. -/
theorem actualOldSharpPhysicalFailedFaceBorel432
    (η:ℝ)(p:OldPlaquetteIndex n):
    MeasurableSet {U:Config n|p∈actualOldStartupFailed432 η U}:=by
  by_cases hp:p.2.1<p.2.2
  · have he:{U:Config n|p∈actualOldStartupFailed432 η U}=
      {U:Config n|η<Real.sqrt (actualChordSquared (plaquette U p.1 p.2.1 p.2.2))}:=by
        ext U
        simp [actualOldStartupFailed432,hp]
    rw [he]
    exact (isOpen_lt continuous_const (actualOldSharpPhysicalChordContinuous432 p)).measurableSet
  · have he:{U:Config n|p∈actualOldStartupFailed432 η U}=∅:=by
      ext U
      simp [actualOldStartupFailed432,hp]
    rw [he]
    exact MeasurableSet.empty

def actualOldSharpFailureIndicatorNat432(η:ℝ)(p:OldPlaquetteIndex n)(U:Config n):ℕ:=
  if p∈actualOldStartupFailed432 η U then 1 else 0

theorem actualOldSharpFailureIndicatorNatMeasurable432(η:ℝ)(p:OldPlaquetteIndex n):
    Measurable (actualOldSharpFailureIndicatorNat432 η p):=by
  unfold actualOldSharpFailureIndicatorNat432
  exact measurable_const.ite (actualOldSharpPhysicalFailedFaceBorel432 η p) measurable_const

theorem actualOldSharpCountNatEq432(η:ℝ)(U:Config n):
    (actualOldStartupFailed432 η U).card=
      ∑p:OldPlaquetteIndex n,actualOldSharpFailureIndicatorNat432 η p U:=by
  classical
  unfold actualOldSharpFailureIndicatorNat432
  rw [←Finset.sum_filter]
  have he:(Finset.univ.filter fun p:OldPlaquetteIndex n=>p∈actualOldStartupFailed432 η U)=
      actualOldStartupFailed432 η U:=by ext p;simp
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem actualOldSharpCountNatMeasurable432(η:ℝ):
    Measurable (fun U:Config n=>(actualOldStartupFailed432 η U).card):=by
  classical
  simp_rw [actualOldSharpCountNatEq432]
  exact Finset.measurable_sum _ (fun p _=>actualOldSharpFailureIndicatorNatMeasurable432 η p)

/-- Exact actual finite failed-count Borel partition in the
same original physical link law. This discharges hPart of
the original finite polynomial interpolation. -/
theorem actualOldSharpPhysicalCountPartBorel432
    (η:ℝ)(j:ActualOldSharpCountIndex432 n):
    MeasurableSet {U:Config n|actualOldSharpCount432 η U=j}:=by
  have he:{U:Config n|actualOldSharpCount432 η U=j}=
      (fun U:Config n=>(actualOldStartupFailed432 η U).card) ⁻¹' {j.val}:=by
    ext U
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
  rw [he]
  exact (actualOldSharpCountNatMeasurable432 η).measurableSet_preimage (measurableSet_singleton j.val)

/-- Direct original physical normalized quotient derivative
with actual Borel face/count receipts removed. Remaining
hF,hW integrate same actual U01 fieldWord/vacuum and actual
parameter denominator hZ does not vanish. -/
theorem actualU01SharpConnectedPhysicalDerivativeBorel432
    (r:ActualU1FiniteRegulator)(q:ActualU1FiniteSourceRequest r)(η:ℝ)
    (hF:Integrable (actualU01SharpSourceDensity432 r q) (linkMeasure r.geometry.n))
    (hW:Integrable (actualU01SharpVacuumDensity432 r) (linkMeasure r.geometry.n))
    (z:ℂ)(hZ:actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z≠0):
    HasDerivAt (actualU01SharpComplexFunctional432 r q η)
      (∑p:OldPlaquetteIndex r.geometry.n,
        (actualOldSharpComplexMarkedIntegral432 η
          (actualU01SharpSourceDensity432 r q) z p/
          actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) z-
          actualU01SharpComplexFunctional432 r q η z *
            (actualOldSharpComplexMarkedIntegral432 η
              (actualU01SharpVacuumDensity432 r) z p/
              actualOldSharpComplexIntegral432 η
                (actualU01SharpVacuumDensity432 r) z))) z:=
  actualU01SharpConnectedPhysicalDerivative432 r q η hF hW
    (actualOldSharpPhysicalCountPartBorel432 η)
    (actualOldSharpPhysicalFailedFaceBorel432 η) z hZ

end
end XuGap
