import ActualOldNativeCanonicalUsedHeldSectorIntegral432
import XuGap.OriginalMarkedGaussianProbability944

/-! Literal original real comparison Gaussian on the actual used
coordinate roster of the same original held Windows.  Its covariance
is (y/a0) C[I,I], a principal marginal, not a conditional Gaussian
or an independent second sample. Positivity of the original
selected covariance remains an explicit admission. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

def actualOldNativeUsedSelectedRealCovariance432
    (w:Windows I G)(A:Rows G R)(used:Finset I)(y a0:ℝ):Matrix used used ℝ:=
  (y/a0) • (w.cov A).submatrix Subtype.val Subtype.val

def actualOldNativeUsedSelectedRealGaussian432
    (w:Windows I G)(A:Rows G R)(used:Finset I)(y a0:ℝ):Measure (used→ℝ):=
  originalGaussianMeasure944 (actualOldNativeUsedSelectedRealCovariance432 w A used y a0)⁻¹

theorem actualOldNativeUsedSelectedRealCovariancePD432
    (w:Windows I G)(A:Rows G R)(used:Finset I)(y a0:ℝ)
    (hC:(w.cov A).PosDef)(hy:0<y)(ha:0<a0):
    (actualOldNativeUsedSelectedRealCovariance432 w A used y a0).PosDef:=by
  unfold actualOldNativeUsedSelectedRealCovariance432
  exact (originalSelectedCovariancePD944 (w.cov A) hC
    ⟨Subtype.val,Subtype.val_injective⟩).smul (div_pos hy ha)

theorem actualOldNativeUsedSelectedRealGaussianProbability432
    (w:Windows I G)(A:Rows G R)(used:Finset I)(y a0:ℝ)
    (hC:(w.cov A).PosDef)(hy:0<y)(ha:0<a0):
    IsProbabilityMeasure (actualOldNativeUsedSelectedRealGaussian432 w A used y a0):=
  originalGaussianProbability944 _ (actualOldNativeUsedSelectedRealCovariancePD432 w A used y a0 hC hy ha).inv
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUsedSelectedRealGaussianProbability432
