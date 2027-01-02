import ActualOldNativeOriginalPositiveXiLaw432
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Actual FIRST positive finite repair instruction law. Fine factor
lives on raw doubled 2N, coarse on M. The MID N forest has no
additional Xi draw or normalization. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualNativeFaceSelectorBall851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable (N M:ℕ+) (H:ℕ)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
local instance : Fintype PhysicalSignedTagGroup := Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R) := Classical.decEq _
local instance (q:ℕ)[NeZero q]:NeZero (384*q) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne q)⟩
abbrev ActualFirstPositiveXiDraw432:Type := 
  ActualOriginalPositiveXi432 (n := (N*2).val) H×ActualOriginalPositiveXi432 (n := M.val) H
def actualFirstPositiveXiWeight432(b:ActualFirstPositiveXiDraw432 N M H):ℝ := 
  instructionLaw (384*(1000*H)) b.1.val*instructionLaw (384*(1000*H)) b.2.val
theorem actualFirstPositiveXiWeightNonnegative432(b:ActualFirstPositiveXiDraw432 N M H):
    0≤actualFirstPositiveXiWeight432 N M H b := 
  mul_nonneg b.1.property.le b.2.property.le
theorem actualFirstPositiveXiWeightMass432(hf:768000*H<(N*2).val) (hc:768000*H<M.val):
    ∑b:ActualFirstPositiveXiDraw432 N M H,actualFirstPositiveXiWeight432 N M H b=1 := 
  actualOriginalPositiveXiPairMass432 H hf hc
variable {Z:Type}[MeasurableSpace Z]
def actualFirstPositiveXiFiniteAverage432(f:ActualFirstPositiveXiDraw432 N M H → Z → ℂ) (z:Z):ℂ := 
  ∑b:ActualFirstPositiveXiDraw432 N M H,(actualFirstPositiveXiWeight432 N M H b:ℂ)*f b z
theorem actualFirstPositiveXiAverageBorel432(f:ActualFirstPositiveXiDraw432 N M H → Z → ℂ)
    (h:∀b,Measurable (f b)):
    Measurable (actualFirstPositiveXiFiniteAverage432 N M H f) := by
  unfold actualFirstPositiveXiFiniteAverage432
  exact Finset.measurable_sum _ (fun b _=>measurable_const.mul (h b))
theorem actualFirstPositiveXiFiniteAverageIntegral432(μ:Measure Z)
    (f:ActualFirstPositiveXiDraw432 N M H → Z → ℂ) (h:∀b,Integrable (f b) μ):
    (∫z,actualFirstPositiveXiFiniteAverage432 N M H f z ∂μ)=
      ∑b:ActualFirstPositiveXiDraw432 N M H,(actualFirstPositiveXiWeight432 N M H b:ℂ)*(∫z,f b z∂μ) := by
  classical
  unfold actualFirstPositiveXiFiniteAverage432
  rw [integral_finsetSum Finset.univ (fun b _=>(h b).const_mul _)]
  exact Finset.sum_congr rfl (fun b _=>integral_const_mul _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPositiveXiWeightMass432
#print axioms Step17Source.Occupied.Marked.actualFirstPositiveXiAverageBorel432
#print axioms Step17Source.Occupied.Marked.actualFirstPositiveXiFiniteAverageIntegral432
