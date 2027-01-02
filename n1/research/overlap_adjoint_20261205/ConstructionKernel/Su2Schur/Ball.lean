import Su2Schur.Transpose
import Su2Schur.Uniform

/-! The full complex polydisc has volume-independent operator norm bounds. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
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
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m M : ℝ} {U : Config (n*3)} {d : Window} {u : Chart (n*3)}

omit [NeZero n] in
theorem unweighted (A : Matrix (Slot n) (Slot l) ℂ) :
    Weighted.weight (slots 0) (slots 0) A = A := by
  ext
  simp [Weighted.entry,slots]

theorem mean_bound (U : Config (n*3)) (hm : 0 ≤ M) (hd : Room d M)
    (hu : Inside d.radius u) :
    ‖chartMean (move U u)‖ ≤ 2 ∧ ‖(chartMean (move U u))ᵀ‖ ≤ 2 := by
  obtain ⟨ha,hb,_⟩ := avg_control hm (t:=0) (f:=0) le_rfl (width_pos hm).le
    (by intro x μ; simp) (in_ball U hd hm hu)
  rw [show coarse (0:Site (n*3) → ℝ) = 0 from rfl,unweighted] at ha hb
  have hh : ‖((Real.sqrt 3:ℝ):ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (by norm_num [Real.one_le_sqrt])
  rw [chartMean,Matrix.transpose_smul,norm_smul,norm_smul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hh).trans ha,
    (mul_le_of_le_one_left (norm_nonneg _) hh).trans hb⟩

theorem chart_bounds (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) (hu : Inside d.radius u) :
    ‖covariance m (move U u)‖ ≤ 20000 ∧ ‖chartResponse m (move U u)‖ ≤ 120000 ∧
    ‖chartReduced m (move U u)‖ ≤ 720003 := by
  have hc : ‖covariance m (move U u)‖ ≤ 20000 := by
    have hx := (chart_inverse h hm hM (t:=0) (f:=0) le_rfl (width_pos (hm.trans hM)).le
      (by intro x μ; simp) (in_ball U hd (hm.trans hM) hu)).2.2
    rw [unweighted] at hx
    exact hx
  have hp : ‖precision n‖ = 3 := by rw [precision,norm_smul,charge_norm,mul_one]; norm_num
  obtain ⟨ha,hb⟩ := mean_bound U (hm.trans hM) hd hu
  have hr : ‖chartResponse m (move U u)‖ ≤ 120000 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_mul hc ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hb hp.le (norm_nonneg _) (by norm_num))) (norm_nonneg _) (by norm_num)).trans
    norm_num
  refine ⟨hc,hr,(norm_sub_le _ _).trans ?_⟩
  apply (add_le_add hp.le ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hp.le ha (norm_nonneg _) (by norm_num)))
      hr (norm_nonneg _) (by norm_num)))).trans
  norm_num

end XuGap.Su2Construction.Schur
end
