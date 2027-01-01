import MagneticVacuum.Commute

/-! Specialize the Clifford calculation of XuGap.ActualU2FlatKinetic to commuting magnetic transport. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open XuGap.ActualU1WilsonGapAlgebraU01
open scoped ComplexOrder

variable {n : ℕ} [NeZero n]

theorem flat_diff_commute (μ ν : Fin 4) : Commute ((flat n).diff μ) ((flat n).diff ν) := by
  let W := flat n
  have h : Switch (W.T μ) (W.T ν) 0 := Switch.fromCommute (flat_commute μ ν)
  have hh := W.diff_switch (W.diff_switch h).symm
  change ‖W.diff ν * W.diff μ - W.diff μ * W.diff ν‖ ≤ 0 at hh
  have hz : W.diff ν * W.diff μ - W.diff μ * W.diff ν = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  exact (sub_eq_zero.mp hz).symm

theorem flat_lap_diff_commute (μ ν : Fin 4) : Commute ((flat n).lap μ) ((flat n).diff ν) := by
  let W := flat n
  have h : Switch (W.T ν) (W.T μ) 0 := Switch.fromCommute (flat_commute ν μ)
  have hh := W.lap_switch (W.diff_switch h).symm
  change ‖W.lap μ * W.diff ν - W.diff ν * W.lap μ‖ ≤ 0 at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

def kinetic (n : ℕ) [NeZero n] : Op n := ∑ μ : Fin 4, (flat n).gamma μ * (flat n).diff μ
def WilsonEven (n : ℕ) [NeZero n] : Op n := -1 + ∑ μ : Fin 4, (flat n).lap μ

theorem kinetic_star : star (kinetic n) = -kinetic n := by
  unfold kinetic
  rw [star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let W := flat n
  change star (W.gamma i * W.diff i) = -(W.gamma i * W.diff i)
  rw [star_mul, W.gammaSA, W.diff_skew, neg_mul, ← (W.spin_diff i i).eq]

theorem WilsonEven_star : star (WilsonEven n) = WilsonEven n := by
  unfold WilsonEven
  simp only [star_add, star_neg, star_one, star_sum, WilsonFrame.lap_star]

theorem kinetic_pair_cancel (μ ν : Fin 4) (h : μ ≠ ν) :
    (flat n).gamma μ * (flat n).diff μ * ((flat n).gamma ν * (flat n).diff ν)+
    (flat n).gamma ν * (flat n).diff ν * ((flat n).gamma μ * (flat n).diff μ) = 0 := by
  let W := flat n
  change W.gamma μ * W.diff μ * (W.gamma ν * W.diff ν) + W.gamma ν * W.diff ν * (W.gamma μ * W.diff μ) = 0
  have hpair (i j : Fin 4) : W.gamma i * W.diff i * (W.gamma j * W.diff j) = (W.gamma i * W.gamma j) * (W.diff i * W.diff j) := by
    rw [mul_assoc, ← mul_assoc (W.diff i), ← (W.spin_diff j i).eq, mul_assoc, ← mul_assoc]
  rw [hpair, hpair, W.cliff μ ν h, (flat_diff_commute μ ν).eq]
  simp [neg_mul, W]

theorem kinetic_self_mul (μ : Fin 4) :
    (flat n).gamma μ * (flat n).diff μ * ((flat n).gamma μ * (flat n).diff μ)=
    (flat n).diff μ * (flat n).diff μ := by
  let W := flat n
  change W.gamma μ * W.diff μ * (W.gamma μ * W.diff μ) = W.diff μ * W.diff μ
  rw [mul_assoc, ← mul_assoc (W.diff μ), ← (W.spin_diff μ μ).eq, mul_assoc, ← mul_assoc, W.gammaSq, one_mul]

theorem kinetic_square : kinetic n * kinetic n = ∑ i : Fin 4, (flat n).diff i * (flat n).diff i := by
  let W := flat n
  let B (i : Fin 4) : Op n := W.gamma i * W.diff i
  change (∑ i, B i) * (∑ i, B i) = _
  have h : (∑ i, B i) * (∑ i, B i)=
      (B 0 * B 0 + B 1 * B 1 + B 2 * B 2 + B 3 * B 3)+
      (B 0 * B 1 + B 1 * B 0) + (B 0 * B 2 + B 2 * B 0) + (B 0 * B 3 + B 3 * B 0)+
      (B 1 * B 2 + B 2 * B 1) + (B 1 * B 3 + B 3 * B 1) + (B 2 * B 3 + B 3 * B 2) := by
    simp only [Fin.sum_univ_four]
    noncomm_ring
  rw [h]
  have hcancel (i j : Fin 4) (hij : i ≠ j) : B i * B j + B j * B i = 0 := kinetic_pair_cancel i j hij
  have hs (i : Fin 4) : B i * B i = W.diff i * W.diff i := kinetic_self_mul i
  rw [hcancel 0 1 (by decide), hcancel 0 2 (by decide), hcancel 0 3 (by decide),
    hcancel 1 2 (by decide), hcancel 1 3 (by decide), hcancel 2 3 (by decide)]
  simp [hs, Fin.sum_univ_four, W]

theorem kinetic_gram : star (kinetic n) * kinetic n =
    ∑ i : Fin 4, star ((flat n).diff i) * (flat n).diff i := by
  rw [kinetic_star, neg_mul, kinetic_square, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(flat n).diff_skew, neg_mul]

end MagneticVacuum

#print axioms MagneticVacuum.flat_diff_commute
#print axioms MagneticVacuum.flat_lap_diff_commute
#print axioms MagneticVacuum.kinetic_star
#print axioms MagneticVacuum.WilsonEven_star
#print axioms MagneticVacuum.kinetic_pair_cancel
#print axioms MagneticVacuum.kinetic_self_mul
#print axioms MagneticVacuum.kinetic_square
#print axioms MagneticVacuum.kinetic_gram
