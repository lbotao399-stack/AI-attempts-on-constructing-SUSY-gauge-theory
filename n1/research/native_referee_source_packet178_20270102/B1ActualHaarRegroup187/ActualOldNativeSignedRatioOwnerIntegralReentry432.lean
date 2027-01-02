import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/-! Exact integration of original pointwise owner source replacement.
No measurability/integrability of an independently fitted law is used;
this is an algebraic reentry of the same totalized complex integral. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory
noncomputable section
variable {I:Type}[MeasurableSpace I]
theorem actualOldNativeSignedRatioOwnerIntegralReentry432(μ:Measure I)
    (part Zratio base detTail:ℂ)(ratio tilted owner obs dens:I→ℂ)
    (hPoint:∀z,part*tilted z=base*detTail*owner z*obs z):
    part*(Zratio*(∫z,ratio z*tilted z*dens z ∂μ))=
      base*detTail*Zratio*(∫z,ratio z*owner z*obs z*dens z ∂μ):=by
  calc
    _=Zratio*(part*(∫z,ratio z*tilted z*dens z ∂μ)):=by ring
    _=Zratio*(∫z,part*(ratio z*tilted z*dens z) ∂μ):=by rw [integral_const_mul]
    _=Zratio*(∫z,(base*detTail)*(ratio z*owner z*obs z*dens z) ∂μ):=by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z=>by
        calc
          _=ratio z*(part*tilted z)*dens z:=by ring
          _=_:=by rw [hPoint z];ring
    _=_:=by rw [integral_const_mul];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRatioOwnerIntegralReentry432
