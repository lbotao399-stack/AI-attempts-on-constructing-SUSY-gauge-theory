import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Exact centered odd signed moment for the first isolated
physical strength. Rebind to actual even complex Gaussian
density, not a separately drawn comparison law. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open MeasureTheory
variable {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
variable (neg:Z→Z)(hNeg:MeasurePreserving neg μ μ)

theorem actualFirstCenteredOddMoment432 (f:Z→ℂ)
    (hOdd:∀z,f (neg z)= -f z):∫z,f z ∂μ=0:=by
  have h: (∫z,f z ∂μ) = ∫z,f (neg z) ∂μ:=(hNeg.integral_comp' f).symm
  simp_rw [hOdd,integral_neg] at h
  linear_combination h/2

/-- A signed linear zero moment is removed BEFORE absolute
value; the remainder is subsequently split on a genuine quiet
event only as an estimate, not as a new selected rare factor. -/
theorem actualFirstIsoSubtractedMoment432 (raw lead lin:Z→ℂ)
    (hRaw:Integrable raw μ)(hLead:Integrable lead μ)(hLin:Integrable lin μ)
    (hOdd:∀z,lin (neg z)= -lin z):
    (∫z,(raw z-lead z) ∂μ)=∫z,(raw z-lead z-lin z) ∂μ:=by
  rw [integral_sub (hRaw.sub hLead) hLin,
    actualFirstCenteredOddMoment432 μ neg hNeg lin hOdd,sub_zero]

end Step17Source.Occupied.Marked.OlderReferenceFirst
