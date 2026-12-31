import KernelJets.JointSeries
import WickJets.Actual

/-! The common coefficient evaluation is independent of word and position. The size to the zeroth power records the absence of an extra size loss. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open SignedRows RetainedPaths GroupedPaths
variable {I : Type} {a : chart → I → ℂ} {w : I → ℝ}

def uniform_coefficient (c : Coefficients a K u D w) {x : ℝ} :
    Coefficients a K u (D*(x+1)^0) w where
  value := c.value
  original := c.original
  measured := c.measured
  bound z i y := by simpa only [pow_zero,mul_one] using c.bound z i y

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.uniform_coefficient
