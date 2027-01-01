import B7ActualOldBareEntireMagneticDenominator432
import B7ActualOldBarePhysicalFaceTraceBound432
import B7ActualOldBareExponentialIntegralEntire432

/-! Exact original finite A/P bare partition holomorphy receiver. Genuine
fixed collar-times-Pf integrability and real face measurability supplied
from actual original regulator; no physical volume uniformity. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
variable {n:ℕ}[NeZero n]

theorem magnetic_face_trace_count (U:Config n):|magneticFaceTrace U|≤(6:ℝ)*n^4:=
  actual_face_roster_abs
    (fun x a b=>traceReal (plaquette (LatticeGap.Magnetic.lift U)
       (LatticeGap.Magnetic.embed x) a b)/2)
    (fun x a b=>plaquette_trace_half (LatticeGap.Magnetic.lift U) _ a b)

theorem actual_bareA_entire
    (htrace:Measurable (faceTrace (n:=n)))
    (hInt:Integrable (fun U:Config n=>(faceCollar U:ℂ)*vacuum U 0) (linkMeasure n)):
    Differentiable ℂ (bareEntireA (n:=n)):=by
  have h:=actual_exponentialIntegral_entire (linkMeasure n)
    (faceTrace (n:=n)) (fun U=>(faceCollar U:ℂ)*vacuum U 0) (6*(n:ℝ)^4)
      (by positivity) htrace (Filter.Eventually.of_forall original_face_trace_count) hInt
  convert h using 1
  funext z
  simp only [bareEntireA,exponentialIntegral,mul_assoc]

theorem actual_bareP_entire
    (htrace:Measurable (magneticFaceTrace (n:=n)))
    (hInt:Integrable (fun U:Config n=>(magneticFaceCollar U:ℂ)*
      LatticeGap.Magnetic.berezin U 0 1) (linkMeasure n)):
    Differentiable ℂ (bareEntireP (n:=n)):=by
  have h:=actual_exponentialIntegral_entire (linkMeasure n)
    (magneticFaceTrace (n:=n)) (fun U=>(magneticFaceCollar U:ℂ)*LatticeGap.Magnetic.berezin U 0 1)
    (6*(n:ℝ)^4) (by positivity) htrace (Filter.Eventually.of_forall magnetic_face_trace_count) hInt
  convert h using 1
  funext z
  simp only [bareEntireP,exponentialIntegral,mul_assoc]

end B7ActualOldBarePartition
