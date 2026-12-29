import VisibleModes.VisibleRight

/-! The original massless height, the original positive sea and
a strict physical cutoff. The test is the unscaled centered
coefficient divided by its single vacuum. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing

def visible_cut (b : ℝ) : Op s.reference.geometry.n :=
  ∑ t ∈ heights R U with Real.sqrt t < A*b, atom U t

def visible_word (E : Op s.reference.geometry.n) : ℂ :=
  pfaffianOrdered n (X * E * sea_covariance U s.mass * Xᵀ)

include hu hr in
theorem visible_skew (b : ℝ) :
    Skew (X * visible_cut s U b * sea_covariance U s.mass * Xᵀ) := by
  have a : (visible_cut s U b * sea_covariance U s.mass)ᵀ =
      -(visible_cut s U b * sea_covariance U s.mass) := by
    simp only [visible_cut,sea_covariance,Finset.sum_mul,Matrix.transpose_sum,
      ← Matrix.mul_assoc,sea_at_skew _ U hu (residual_mass_pos s hr) s.mass_le_one,
      Finset.sum_neg_distrib]
  have e : (X * visible_cut s U b * sea_covariance U s.mass * Xᵀ)ᵀ =
      -(X * visible_cut s U b * sea_covariance U s.mass * Xᵀ) := by
    rw [Matrix.mul_assoc X,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,
      a,Matrix.neg_mul,Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  intro i j
  exact congrArg (fun M => M i j) e

include hu hr in
theorem visible_defect [NeZero n] (b : ℝ)
    (hw : visible_word s U X (visible_cut s U b) ≠ 0) :
    n ≤ B.rank + visible_rank X (visible_cut s U b) B :=
  visible_implication X _ _ B (visible_skew s U hu hr X b) hw

theorem visible_cut_entry (b : ℝ) (i j : Fin n) :
    (X * visible_cut s U b * sea_covariance U s.mass * Xᵀ) i j =
      ∑ t ∈ heights R U with Real.sqrt t < A*b,
        sea_at U s.mass t (X i) (X j) := by
  simp only [visible_cut,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sea_at,sea_covariance,Matrix.mul_assoc X (atom U t), ← Matrix.mul_assoc (atom U t)]
  rfl

#print axioms XuGap.visible_cut
#print axioms XuGap.visible_word
#print axioms XuGap.visible_skew
#print axioms XuGap.visible_defect
#print axioms XuGap.visible_cut_entry
end XuGap
