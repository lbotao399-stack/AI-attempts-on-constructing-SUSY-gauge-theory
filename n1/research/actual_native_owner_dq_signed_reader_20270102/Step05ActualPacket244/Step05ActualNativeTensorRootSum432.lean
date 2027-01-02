import Step05ActualNativeRootPinAlgebra432
import Step05ActualNativeTensorZeroExtension432

/-! Different actual physical root populations form a genuine
disjoint sum; exact polynomial and pinned mass are additive (no
identification of fine, inherited, and noise root labels). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R S I X:Type}[Fintype R][Fintype S][Fintype I][DecidableEq I]
variable {k:ℕ}

def rawTopNativeTensorRootSum432(T:R→(Fin k→I)→ℝ)(H:S→(Fin k→I)→ℝ):(R⊕S)→(Fin k→I)→ℝ:=
  Sum.elim T H

theorem rawTopNativeTensorRootSumPolynomial432(T:R→(Fin k→I)→ℝ)(H:S→(Fin k→I)→ℝ)(v:I→ℝ):
    rawTopNativeTensorPolynomial432 (rawTopNativeTensorRootSum432 T H) v=
      rawTopNativeTensorPolynomial432 T v+rawTopNativeTensorPolynomial432 H v:=by
  classical
  unfold rawTopNativeTensorPolynomial432 rawTopNativeTensorRootSum432
  rw [Fintype.sum_sum_type]
  rfl

variable [PseudoMetricSpace X]
theorem rawTopNativeTensorRootSumRootPin432(r0:R→X)(s0:S→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(H:S→(Fin k→I)→ℝ)(A B:ℝ)
    (hA:rawTopNativeRootPinBound432 r0 i0 ρ T A)(hB:rawTopNativeRootPinBound432 s0 i0 ρ H B):
    rawTopNativeRootPinBound432 (Sum.elim r0 s0) i0 ρ (rawTopNativeTensorRootSum432 T H) (A+B):=by
  classical
  refine ⟨add_nonneg hA.1 hB.1,?_,?_⟩
  · intro r
    rcases r with r|r
    · exact (hA.2.1 r).trans (le_add_of_nonneg_right hB.1)
    · exact (hB.2.1 r).trans (le_add_of_nonneg_left hA.1)
  · intro s i
    unfold rawTopNativePinnedTensorMass432 rawTopNativeTensorRootSum432
    rw [Fintype.sum_sum_type]
    exact add_le_add (hA.2.2 s i) (hB.2.2 s i)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorRootSumPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorRootSumRootPin432
