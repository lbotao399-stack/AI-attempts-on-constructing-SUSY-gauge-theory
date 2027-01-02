import Su2Quartic.Sign

/-! The physical massive sign and exact mixed resolvent bound. The hypotheses permit the massless unlifted operator to be singular. -/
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


open XuGap.Su2Construction.Network
open XuGap.Su2Construction.Weighted
variable {β m M t : ℝ} {d : Window}

variable [NeZero n] {U W : Config n} {f g : Site n → ℝ}

def massCost (s m : ℝ) : ℝ := |1-m| * 20768 * (Real.exp (2*s) * 16)

theorem change_massive (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (m : ℝ) (hu : 2*d.rate ≤ 1/16384) (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots f) (slots g) (massive U m - massive W m)‖ ≤
      massCost (2*d.rate) m * change f g (actual U) (actual W) := by
  have hx := mixed_polarity (slots f) (slots g)
    ((sharp_slack hU).trans (by norm_num)) ((sharp_slack hW).trans (by norm_num))
    (tilted_H hU hu hf) (tilted_H hW hu hg)
  have h := hx.trans (mul_le_mul_of_nonneg_left
    (change_wilson (by linarith [d.rate_pos]) hu hf hg U W) (by norm_num))
  rw [← actual_dirac,← actual_dirac,dirac,dirac,add_sub_add_left_eq_sub,← smul_sub,
    ← smul_sub,add_sub_add_left_eq_sub,← Matrix.mul_sub,map_smul,map_smul,
    Weighted.compose _ (slots f),norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  have hy := norm_mul_le (Weighted.weight (slots f) (slots f) chir)
    (Weighted.weight (slots f) (slots g) (polarity (wilsonH U) - polarity (wilsonH W)))
  rw [show Weighted.weight (slots f) (slots f) chir = chir from Weighted.spin _ _,grading_norm,one_mul] at hy
  rw [show Weighted.weight (slots f) (slots f) chir = chir from Weighted.spin _ _]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hy.trans h) (by norm_num : (0:ℝ) ≤ 1/2)) (abs_nonneg _)).trans_eq
  unfold massCost
  ring

omit [NeZero n] in
theorem inverse_comparison (f g : Slot n → ℝ) (A B : Op n) (ha : IsUnit A) (hb : IsUnit B)
    (hx : ‖Weighted.weight f f A⁻¹‖ ≤ 20000) (hy : ‖Weighted.weight g g B⁻¹‖ ≤ 20000) :
    ‖Weighted.weight f g (A⁻¹ - B⁻¹)‖ ≤ 400000000 * ‖Weighted.weight f g (A-B)‖ := by
  have he : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),Matrix.mul_one,Matrix.one_mul]
  rw [he,Weighted.compose f g,Weighted.compose f f]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
    hy (norm_nonneg _) (by positivity)).trans_eq
  rw [map_sub,map_sub,norm_sub_rev]
  ring

end XuGap.Su2Construction.Quartic
end
