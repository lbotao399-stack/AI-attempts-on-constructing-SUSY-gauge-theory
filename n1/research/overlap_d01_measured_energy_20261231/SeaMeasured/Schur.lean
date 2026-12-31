import SeaMeasured.Gram

/-! A one-sided estimate on the integrated real matrix suffices for nonnegative coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {ι : Type*} (I : Finset ι) (z : ι → ℝ)
variable (A B : ι → ι → ℝ) {M P : ℝ}
theorem schur (hz : ∀ i ∈ I, 0 ≤ z i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, A i j ≤ B i j)
    (hb : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ B i j)
    (hs : ∀ i ∈ I, ∀ j ∈ I, B i j = B j i)
    (hr : ∀ i ∈ I, ∑ j ∈ I, B i j ≤ M) :
    (∑ i ∈ I, ∑ j ∈ I, (z i * z j) * A i j) ≤ (∑ i ∈ I, z i ^ 2) * M := by
  let f (i j : ι) := z i ^ 2 * B i j
  have hm : (∑ i ∈ I, ∑ j ∈ I, f i j) ≤ (∑ i ∈ I, z i ^ 2) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [show (∑ j ∈ I, f i j) = z i ^ 2 * ∑ j ∈ I, B i j from (Finset.mul_sum _ _ _).symm]
      exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have e : (∑ i ∈ I, ∑ j ∈ I, f j i) = ∑ i ∈ I, ∑ j ∈ I, f i j :=
    Finset.sum_comm
  have p : (∑ i ∈ I, ∑ j ∈ I, (z i * z j) * A i j) ≤
      ∑ i ∈ I, ∑ j ∈ I, (f i j + f j i)/2 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    apply (mul_le_mul_of_nonneg_left (hd i hi j hj) (mul_nonneg (hz i hi) (hz j hj))).trans
    dsimp [f]
    rw [← hs i hi j hj]
    linarith only [mul_nonneg (sq_nonneg (z i - z j)) (hb i hi j hj)]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,e] at p
  linarith only [hm,p]

#print axioms XuGap.SeaMeasured.schur

end XuGap.SeaMeasured
