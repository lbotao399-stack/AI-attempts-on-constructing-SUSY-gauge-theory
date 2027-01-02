import ActualOldNativeOriginalXiPositivePairJointRoles432
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851 MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (q:ℕ)[NeZero q]:NeZero (384*q):=⟨by have hq:=NeZero.ne q;omega⟩
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}[MeasurableSpace Z]

section XiAverage
variable (H:ℕ)
def actualOldNativeXiPairWeight432 (b:ActualXiPositivePairDraw432 n m H):ℝ:=
  instructionLaw (384*(1000*H)) b.1.val * instructionLaw (384*(1000*H)) b.2.val

theorem actualOldNativeXiPairWeightNonnegative432 (b:ActualXiPositivePairDraw432 n m H):
    0≤actualOldNativeXiPairWeight432 H b:=
  mul_nonneg b.1.property.le b.2.property.le

theorem actualOldNativeXiPairWeightMass432 (hf:768000*H<n)(hc:768000*H<m):
    ∑b:ActualXiPositivePairDraw432 n m H,actualOldNativeXiPairWeight432 H b=1:=
  actualOriginalPositiveXiPairMass432 H hf hc

/-- Exact finite sum over original positive draw support. This adds
no normalization and never multiplies separate averages of factors
that depend on the same draw. -/
def actualOldNativeXiFiniteAverage432 (f:ActualXiPositivePairDraw432 n m H→Z→ℂ)(z:Z):ℂ:=
  ∑b:ActualXiPositivePairDraw432 n m H,(actualOldNativeXiPairWeight432 H b:ℂ)*f b z

theorem actualOldNativeXiFiniteAverageBorel432 (f:ActualXiPositivePairDraw432 n m H→Z→ℂ)
    (h:∀b,Measurable (f b)):
    Measurable (actualOldNativeXiFiniteAverage432 H f):=by
  unfold actualOldNativeXiFiniteAverage432
  exact Finset.measurable_sum _ (fun b _=>measurable_const.mul (h b))

theorem actualOldNativeXiFiniteAverageNorm432
    (hf:768000*H<n)(hc:768000*H<m)
    (f:ActualXiPositivePairDraw432 n m H→Z→ℂ)(z:Z)(B:ℝ)(h:∀b,‖f b z‖≤B):
    ‖actualOldNativeXiFiniteAverage432 H f z‖≤B:=by
  classical
  unfold actualOldNativeXiFiniteAverage432
  calc
    ‖∑b:ActualXiPositivePairDraw432 n m H,(actualOldNativeXiPairWeight432 H b:ℂ)*f b z‖≤
        ∑b:ActualXiPositivePairDraw432 n m H,‖(actualOldNativeXiPairWeight432 H b:ℂ)*f b z‖:=norm_sum_le _ _
    _ ≤ ∑b:ActualXiPositivePairDraw432 n m H,actualOldNativeXiPairWeight432 H b*B:=by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actualOldNativeXiPairWeightNonnegative432 H b)]
      exact mul_le_mul_of_nonneg_left (h b) (actualOldNativeXiPairWeightNonnegative432 H b)
    _ = B:=by rw [←Finset.sum_mul,actualOldNativeXiPairWeightMass432 H hf hc,one_mul]

#print axioms actualOldNativeXiFiniteAverageBorel432
#print axioms actualOldNativeXiFiniteAverageNorm432

theorem actualOldNativeXiFiniteAverageIntegral432 (μ:Measure Z)
    (f:ActualXiPositivePairDraw432 n m H→Z→ℂ)(h:∀b,Integrable (f b) μ):
    (∫z, actualOldNativeXiFiniteAverage432 H f z ∂μ)=
      ∑b:ActualXiPositivePairDraw432 n m H,(actualOldNativeXiPairWeight432 H b:ℂ)*(∫z,f b z∂μ):=by
  classical
  unfold actualOldNativeXiFiniteAverage432
  rw [integral_finsetSum Finset.univ (fun b _=>(h b).const_mul _)]
  exact Finset.sum_congr rfl (fun b _=>integral_const_mul _ _)

#print axioms actualOldNativeXiFiniteAverageIntegral432
end XiAverage

end
end Step17Source.Occupied.Marked
