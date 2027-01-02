import Su2Quartic.Coincidence

/-! The two vacuum weights and their exact relation before and after Haar disintegration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

/-- Retained-variable integration replaces the lifted weight by the original
physical Pfaffian even if the latter vanishes. -/
theorem field_identity (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) (p : Bra (Slot n)) :
    (gaugeDensity β U:ℂ) * fieldKet U m (pull (mean U) (1/3) p) =
      (density β m U:ℂ) * ordered (responseMatrix β m U) p := by
  have h := pointwise_image e hm β U p 1
  rw [mul_one,image_one e hm,mul_smul_comm,map_smul,smul_eq_mul,
    ← precision_density _ (response_skew _ _ _)] at h
  exact h

theorem marginal (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    (density β m U:ℂ) *
      pfaffianOrdered (slotCount n) (orderedMatrix (responseMatrix β m U)) =
      (gaugeDensity β U:ℂ) * vacuum U m := by
  rw [← on_unit,← field_identity e hm,pull_unit,field_empty]

theorem fiber_marginal (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    ordered (0:Op n) (polynomial e hm β V) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * vacuum U m) V := by
  have ht (U : Config (n*3)) :
      ordered (0:Op n) (Joint.weight (responseMatrix β m U)) =
      pfaffianOrdered (slotCount n) (orderedMatrix (responseMatrix β m U)) := by
    rw [← on_unit,precision_density _ (response_skew _ _ _),one_mul]
  rw [polynomial_read]
  simp only [ht,marginal e hm]

theorem marginal_ratio (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    integrateFiber (fun U => (gaugeDensity β U:ℂ) * vacuum U m) V =
    (partition β m V:ℂ) * expectation β m V
      (fun U => pfaffianOrdered (slotCount n) (orderedMatrix (responseMatrix β m U))) := by
  by_cases hz : partition β m V = 0
  · rw [← fiber_marginal e hm,absent e hm hz,hz,map_zero,Complex.ofReal_zero,zero_mul]
  unfold expectation
  simp only [marginal e hm]
  exact (mul_div_cancel₀ _ (by exact_mod_cast hz : (partition β m V:ℂ) ≠ 0)).symm

end XuGap.Su2Construction.Quartic
end
