import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
namespace XuGap.NativeStationaryMixedGaussian947
noncomputable section
open scoped BigOperators
variable {I:Type*} [Fintype I]

/-- Fixed ordered cubic coefficients, with no assumption of tensor
symmetry. This is the Gaussian Wick contraction of one linear
source with all three possible derivative recipients. -/
def cubicGradientMean (C:I→I→ℝ) (A:I→I→I→ℝ) (i:I):ℝ:=
  ∑j,∑k,(A i j k+A j i k+A j k i)*C j k

def linearCubicCov (C:I→I→ℝ) (A:I→I→I→ℝ) (w:I→ℝ):ℝ:=
  ∑r,∑i,∑j,∑k,w r*A i j k*
    (C r i*C j k+C r j*C i k+C r k*C i j)

/-- Literal finite Wick IBP for the cubic ordered terms. No
independence of real gauge coordinates or omitted cross rows. -/
theorem cubic_wick_ibp (C:I→I→ℝ) (A:I→I→I→ℝ) (w:I→ℝ):
    linearCubicCov C A w=
      ∑r,∑i,w r*C r i*cubicGradientMean C A i := by
  unfold linearCubicCov cubicGradientMean
  apply Finset.sum_congr rfl
  intro r _
  have hA:(∑i:I,∑j:I,∑k:I,w r*A i j k*
      (C r i*C j k+C r j*C i k+C r k*C i j))=
      (∑i:I,∑j:I,∑k:I,w r*C r i*A i j k*C j k)+
      (∑i:I,∑j:I,∑k:I,w r*C r j*A i j k*C i k)+
      (∑i:I,∑j:I,∑k:I,w r*C r k*A i j k*C i j):=by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hA]
  have h2:(∑i:I,∑j:I,∑k:I,w r*C r j*A i j k*C i k)=
      ∑i:I,∑j:I,∑k:I,w r*C r i*A j i k*C j k:=Finset.sum_comm
  have h3:(∑i:I,∑j:I,∑k:I,w r*C r k*A i j k*C i j)=
      ∑i:I,∑j:I,∑k:I,w r*C r i*A j k i*C j k:=by
    calc
      _=∑i:I,∑k:I,∑j:I,w r*C r k*A i j k*C i j:=by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _=_:=Finset.sum_comm
  rw [h2,h3]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end XuGap.NativeStationaryMixedGaussian947
#print axioms XuGap.NativeStationaryMixedGaussian947.cubic_wick_ibp
