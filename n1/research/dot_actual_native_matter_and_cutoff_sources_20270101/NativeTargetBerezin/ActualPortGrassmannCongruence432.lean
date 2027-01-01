import ActualPortGrassmannCreation432
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal quadratic Grassmann form transports by transpose
congruence, with the same generator normalization as the target. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortGrassMapGen432 (U:Op n)(i:n):
    ExteriorAlgebra.map U.toLin' (actualPortGrassGen432 i)=
      ∑ a,U a i • actualPortGrassGen432 a := by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  have h : U.toLin' (Pi.single i 1) = ∑ a,U a i • (Pi.single a 1:n→ℂ) := by
    ext a
    simp [Matrix.toLin'_apply,Matrix.mulVec_single_one,Pi.single_apply]
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

theorem actualPortSumFour432 {A:Type*}[AddCommMonoid A](f:n→n→n→n→A):
    (∑ i,∑ j,∑ a,∑ b,f i j a b) =
      ∑ a,∑ b,∑ j,∑ i,f i j a b := by
  calc
    _ = ∑ i,∑ a,∑ j,∑ b,f i j a b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ a,∑ i,∑ j,∑ b,f i j a b := Finset.sum_comm
    _ = ∑ a,∑ i,∑ b,∑ j,f i j a b := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ a,∑ b,∑ i,∑ j,f i j a b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]

theorem actualPortGrassMapForm432 (U C:Op n):
    ExteriorAlgebra.map U.toLin' (actualPortGrassForm432 C)=
      actualPortGrassForm432 (U*C*Uᵀ) := by
  unfold actualPortGrassForm432
  simp only [map_smul,map_sum,map_mul,actualPortGrassMapGen432]
  congr 1
  simp only [Finset.sum_mul_sum,smul_mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [actualPortSumFour432]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ring

theorem actualPortGrassMapGaussian432 (U C:Op n):
    ExteriorAlgebra.map U.toLin' (actualPortGrassGaussian432 C)=
      actualPortGrassGaussian432 (U*C*Uᵀ) := by
  unfold actualPortGrassGaussian432
  simp only [map_sum,map_smul,map_pow,actualPortGrassMapForm432]
end
end Paper
#print axioms Paper.actualPortGrassMapGen432
#print axioms Paper.actualPortGrassMapForm432
#print axioms Paper.actualPortGrassMapGaussian432
