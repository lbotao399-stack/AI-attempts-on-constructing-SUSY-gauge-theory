import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
/-! Pointwise exact scalar reentry for original signed ratio tilt:
all actual local determinant/frozen/Haar factors appear once, leaving
one actual nonlocal determinant exponential outside. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeGaussianOwnerTiltedScalar432(base partition bare haar sgPow owner:ℂ)(β:ℂ)
    (dAff Floc Ftotal:ℝ)
    (hPart:partition=base*sgPow*Complex.exp (-(Ftotal:ℂ)))
    (hOwner:owner=bare*Complex.exp (β*(dAff:ℂ))*Complex.exp (-(Floc:ℂ))*sgPow*haar):
    partition*(Complex.exp (β*(dAff:ℂ))*haar*bare)=base*owner*Complex.exp (-((Ftotal-Floc:ℝ):ℂ)):=by
  rw [hPart,hOwner]
  have hExp:Complex.exp (-(Floc:ℂ))*Complex.exp (-((Ftotal-Floc:ℝ):ℂ))=Complex.exp (-(Ftotal:ℂ)):=by
    rw [←Complex.exp_add]
    push_cast
    congr 1;ring
  calc
    _=base*(bare*Complex.exp (β*(dAff:ℂ))*sgPow*haar)*Complex.exp (-(Ftotal:ℂ)):=by ring
    _=base*(bare*Complex.exp (β*(dAff:ℂ))*sgPow*haar)*(Complex.exp (-(Floc:ℂ))*Complex.exp (-((Ftotal-Floc:ℝ):ℂ))):=by rw [hExp]
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianOwnerTiltedScalar432
