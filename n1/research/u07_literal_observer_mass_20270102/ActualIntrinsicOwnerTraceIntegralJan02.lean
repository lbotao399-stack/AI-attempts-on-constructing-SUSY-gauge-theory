import ActualIntrinsicOwnerChartJan02
import ActualIntrinsicTraceCoefficientIntegralJan02
import ActualIntrinsicPhysicalAssignedJan02
import ActualIntrinsicAssignedTraceDecodeJan02
import ActualIntrinsicLocalRarePrefixJan02

/-! Direct actual canonical owner/trace integral on the
same physical chart. Mandatory product is evaluated by
the original owner weight on intrinsic raw owner sets;
optional ratio and nonratio factors, actual chosen rare
prefix, and actual original assigned basis coefficient
remain separate original physical source arguments.
No arbitrary single aggregate score or global p:GB. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I Row Out Ticket γ E Mark RawSeed K:Type*}
 [Fintype I][DecidableEq I][Fintype Row][Fintype Out][LinearOrder Out]
 [DecidableEq Ticket][Fintype γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I Row)
variable (y:ℝ)(β:ℂ)
variable (opt:Finset Ticket)(ratioKey:γ↪Ticket)
variable (ratio:γ→(A.used→ℝ)→ℂ)
variable (optional:Ticket→(A.used→ℝ)→ℂ)
variable (owner: (A.used→ℝ)→ℂ)
variable (rare:(A.used→ℝ)→ℂ)
variable (assigned:(A.used→ℝ)→Finset Out→ℂ)

/-- Exact original signed trace weight. Here owner is
literal actualIntrinsicMandatoryOwnerFactorJan02 on A,
ratio is actual same-Used ratio list, optional is the
literal current physical ticket dispatch (ratio image
deleted), rare the actual source ordered prefix, and
assigned actualIntrinsicPhysicalAssignedJan02. The typed
caller feeds each separately, not a chosen class score. -/
def actualIntrinsicOwnerTraceWeightJan02(z:A.used→ℝ)(o:Finset Out):ℂ:=
  owner z*(∏g:γ,ratio g z)*
    (∏q∈opt \ Finset.univ.image ratioKey,optional q z)*rare z*assigned z o

/-- One original physical Gaussian, same actual Used.
This is the original numerical integration, not a
product of individually integrated factors. -/
def actualIntrinsicOwnerTraceIntegralJan02:CoeffExt (Out:=Out):=
  actualIntrinsicTraceIntegralJan02 A y β
    (actualIntrinsicOwnerTraceWeightJan02 A opt ratioKey ratio optional owner rare assigned)

theorem actualIntrinsicOwnerTraceIntegral_readJan02(o:Finset Out):
    actualOutputCoefficient o
      (actualIntrinsicOwnerTraceIntegralJan02 A y β opt ratioKey ratio optional owner rare assigned)=
    ∫z:A.used→ℝ, (owner z*(∏g:γ,ratio g z)*
      (∏q∈opt \ Finset.univ.image ratioKey,optional q z)*rare z*assigned z o) *
      actualComplexDensity (actualHeldLocalPrecision A.w A.rows A.used y) β z:=by
  exact actualIntrinsicTraceIntegral_readJan02 A y β
    (actualIntrinsicOwnerTraceWeightJan02 A opt ratioKey ratio optional owner rare assigned) o

end
end Step17Source.Occupied.Marked
