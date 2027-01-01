import ActualPortEmuCanonicalWindOptional432
import ActualPortRootedEmuDressedReader432
/-! Exact finite scale of the original physical dressed test when R is
chosen as the inverse lattice spacing a. This accounts for the gluino
engineering dimension only; physical field-strength scaling and
renormalization remain in the prescribed Z coefficients. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Rush YM.CF.Tulip
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

def actualPortEmuPhysicalScaleFactor432(a:ℝ)(f:ActualPortFieldLight432):ℂ:=
  if actualPortFieldOdd432 f then (Real.sqrt ((a⁻¹)^3):ℝ) else ((a:ℂ)⁻¹)^3

theorem actualPortEmuCanonicalPhysicalFactor432 {N:Side}(o x:Site N)(a:ℝ)(f:ActualPortFieldLight432):
    actualPortEmuPreFieldScale432 o (actualPortEmuCanonicalCover432 o x) a⁻¹ f=
      actualPortEmuPhysicalScaleFactor432 a f:=by
  unfold actualPortEmuPreFieldScale432 actualPortEmuPhysicalScaleFactor432 actualPortEmuGain432
  rw [actualPortEmuCanonicalCover432,actualPortEmuCanonicalWind432,mul_one]
  split <;> simp

variable {m B:Side}
theorem actualPortEmuReaderPhysicalScale432(o:Site (CSide m B))(a:ℝ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuReaderScale432 o a⁻¹ w=(w.map fun x=>actualPortEmuPhysicalScaleFactor432 a x.2).prod:=by
  unfold actualPortEmuReaderScale432
  congr 1
  apply List.map_congr_left
  intro x hx
  exact actualPortEmuCanonicalPhysicalFactor432 o x.1 a x.2

theorem actualPortEmuReaderPhysicalScaleNonzero432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (o:Site (CSide m B))(a:ℝ)(ha:0<a)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    (w.map fun x=>actualPortEmuPhysicalScaleFactor432 a x.2).prod≠0:=by
  rw [←actualPortEmuReaderPhysicalScale432 o a w]
  exact actualPortEmuReaderScaleNonzero432 o a⁻¹ (inv_pos.mpr ha) w
end
end Paper
#print axioms Paper.actualPortEmuCanonicalPhysicalFactor432
#print axioms Paper.actualPortEmuReaderPhysicalScale432
#print axioms Paper.actualPortEmuReaderPhysicalScaleNonzero432
