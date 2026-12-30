import SoftRank.Found
import SoftRank.Quota

/-! A native right singular vector yields a test for the ordered row equation by skewness. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

theorem row_inner {I : Type} [Fintype I] (x : I → ℂ) :
    x ⬝ᵥ star x = ((len x ^ 2 : ℝ):ℂ) := by
  simp only [len_sq,dotProduct,Pi.star_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem row_length {I : Type} [Fintype I] (A : Matrix I I ℂ) (i : I) :
    (star A * A) i i = ((len (fun j => A j i) ^ 2 : ℝ):ℂ) := by
  rw [← row_inner]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,dotProduct,Pi.star_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem unit_column (U : Config n) (i : Slot n) : len (fun j => energyFrame U j i) = 1 := by
  have e := row_length (energyFrame U) i
  rw [energyFrame_unitary_left,Matrix.one_apply_eq] at e
  have a : (1:ℝ) = _ := Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact e :
    ((1:ℝ):ℂ) = ((len (fun j => energyFrame U j i) ^ 2 : ℝ):ℂ))
  nlinarith [len_nonneg (fun j => energyFrame U j i)]

theorem unorder_skew (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    (majoranaMatrix U m)ᵀ = -majoranaMatrix U m := by
  ext i j
  have h := skew_majorana β U m ha (slotOrder n i) (slotOrder n j)
  simpa only [orderedMatrix,Equiv.symm_apply_apply,transpose_apply,neg_apply] using h

theorem in_frame (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (majoranaMatrix U m * energyFrame U) * (majoranaMatrix U m * energyFrame U) =
      Matrix.diagonal (fun i => (raised m (energyEigen U i) : ℂ)) := by
  have e : star (majoranaMatrix U m) * majoranaMatrix U m =
      spec (energyFrame U) (raised m ∘ energyEigen U) := by
    rw [majoranaMatrix,Matrix.star_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (star charge),charge_isometry,Matrix.one_mul,massive_energy ha]
  rw [Matrix.star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star (majoranaMatrix U m)),e,
    spec,Matrix.mul_assoc _ (star (energyFrame U)),energyFrame_unitary_left,Matrix.mul_one,
    ← Matrix.mul_assoc,energyFrame_unitary_left,Matrix.one_mul]
  rfl

#print axioms SoftRank.row_inner
#print axioms SoftRank.row_length
#print axioms SoftRank.unit_column
#print axioms SoftRank.unorder_skew
#print axioms SoftRank.in_frame

end SoftRank
end
