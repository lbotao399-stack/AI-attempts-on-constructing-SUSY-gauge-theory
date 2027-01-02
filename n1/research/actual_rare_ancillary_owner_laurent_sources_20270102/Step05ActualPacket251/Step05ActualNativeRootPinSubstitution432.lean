import Step05ActualNativeRootPinAlgebra432

/-! Same rooted ordered physical tensor substitution with one
complete root-and-pin receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {R I J X:Type}[Fintype R][Fintype I][Fintype J][DecidableEq I][DecidableEq J][PseudoMetricSpace X]
variable {k:ℕ}

theorem rawTopNativeRootPinSubstitution432(r0:R→X)(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(B C:ℝ)
    (hT:rawTopNativeRootPinBound432 r0 i0 ρ T B)(hA:rawTopNativeRectCap432 i0 j0 ρ A C):
    rawTopNativeRootPinBound432 r0 j0 ρ (rawTopNativeTensorSubst432 T A) (B*C^k):=
  ⟨mul_nonneg hT.1 (pow_nonneg hA.1 _),
    rawTopNativeTensorSubstRootCap432 r0 i0 j0 ρ hρ T A C B hA.1 hT.2.1 hA.2.1,
    fun s j=>rawTopNativeTensorSubstPinnedCap432 r0 i0 j0 ρ hρ T A C B hA.1 hT.1 s (hT.2.2 s) hA j⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinSubstitution432
