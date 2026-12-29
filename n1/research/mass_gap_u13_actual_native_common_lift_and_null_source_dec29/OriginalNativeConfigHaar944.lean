import XuGap.OriginalNativeBondCoordinateMeas944
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Pi

namespace XuGap
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Config linkMeasure gaugeHaar)
noncomputable section

theorem originalNativeConfigHaarLeft944 (m:ℕ):
    Measure.IsMulLeftInvariant (linkMeasure m):=by
  constructor
  intro g
  exact (measurePreserving_pi (fun _ : Link m=>gaugeHaar) (fun _ : Link m=>gaugeHaar)
    (fun b=>measurePreserving_mul_left gaugeHaar (g b))).map_eq

def originalNativeLinkInsertion944 (m:ℕ) (b:Link m) (a:SU2):Config m:=
  fun i=>if i=b then a else 1

theorem originalNativeLinkInsertAt944 (m:ℕ) (b:Link m) (a:SU2) (U:Config m):
    (originalNativeLinkInsertion944 m b a*U) b=a*U b:=by
  simp [originalNativeLinkInsertion944]

theorem originalNativeLinkInsertElse944 (m:ℕ) (b i:Link m) (h:i≠b) (a:SU2) (U:Config m):
    (originalNativeLinkInsertion944 m b a*U) i=U i:=by
  simp [originalNativeLinkInsertion944,h]

theorem originalNativeConfigLinkIntegral944 (m:ℕ) (b:Link m) (a:SU2) (f:Config m→ℝ):
    (∫ U:Config m,f (originalNativeLinkInsertion944 m b a*U) ∂linkMeasure m)=
      ∫ U:Config m,f U ∂linkMeasure m:=by
  letI:=originalNativeConfigHaarLeft944 m
  exact integral_mul_left_eq_self f (originalNativeLinkInsertion944 m b a)

#print axioms originalNativeConfigHaarLeft944
#print axioms originalNativeLinkInsertAt944
#print axioms originalNativeLinkInsertElse944
#print axioms originalNativeConfigLinkIntegral944
end
end XuGap
