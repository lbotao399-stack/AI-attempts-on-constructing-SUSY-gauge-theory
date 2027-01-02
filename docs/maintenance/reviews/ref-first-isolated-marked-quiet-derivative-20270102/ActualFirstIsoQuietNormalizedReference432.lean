import ActualFirstIsolatedCenteredMoment432
import Mathlib.Tactic

/-! Whole normalized reference cancellation before smooth
principal cutoff; exact identity on the same centered measure.
The hard companion and cutoff error are separately estimated. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open MeasureTheory
variable {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
variable (neg:Z→Z)(hNeg:MeasurePreserving neg μ μ)

/-- Complex density is even and normalized. The centered
linear reference is odd, no truncation of the measure. -/
theorem actualFirstIsoWholeReferenceNormalized432 (D lin:Z→ℂ)(A:ℂ)
    (hD:Integrable D μ)(hLn:Integrable (fun z=>D z*lin z) μ)
    (hMass:∫z,D z ∂μ=1)(hEven:∀z,D (neg z)=D z)
    (hOdd:∀z,lin (neg z)=-lin z):
    (∫z,D z*(A+lin z) ∂μ)=A:=by
  have hZero:(∫z,D z*lin z ∂μ)=0:=by
    apply actualFirstCenteredOddMoment432 μ neg hNeg
    intro z
    rw [hEven,hOdd,mul_neg]
  simp_rw [mul_add]
  rw [integral_add (hD.mul_const A) hLn,integral_mul_const,hMass,hZero,one_mul,add_zero]

/-- Exact principal subtraction before modulus, showing the
full reference cutoff error rather than claiming its mean zero. -/
theorem actualFirstIsoQuietRemainderIdentity432 (χ f lead lin:ℂ):
    χ*f-(lead+lin)=χ*(f-lead-lin)+(χ-1)*(lead+lin):=by ring

theorem actualFirstIsoLinearSplit432 (χ raw principal:ℂ):
    raw=χ*principal+(raw-χ*principal):=by ring

end Step17Source.Occupied.Marked.OlderReferenceFirst
#print axioms Step17Source.Occupied.Marked.OlderReferenceFirst.actualFirstIsoWholeReferenceNormalized432
#print axioms Step17Source.Occupied.Marked.OlderReferenceFirst.actualFirstIsoQuietRemainderIdentity432
