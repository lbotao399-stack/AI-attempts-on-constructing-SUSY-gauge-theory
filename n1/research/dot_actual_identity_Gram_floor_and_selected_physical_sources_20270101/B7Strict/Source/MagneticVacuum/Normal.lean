import MagneticVacuum.Gram
import B7ActualOldOriginalAPPositivePhysicalLaw432

/-! Normality of the flat Wilson part and of the magnetic overlap on the collar. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open XuGap.ActualU1WilsonGapAlgebraU01
variable {n : ℕ} [NeZero n]

theorem WilsonEven_commute_kinetic : Commute (WilsonEven n) (kinetic n) := by
  let W := flat n
  unfold WilsonEven kinetic
  change (-1 + ∑ i, W.lap i) * (∑ j, W.gamma j * W.diff j) = (∑ j, W.gamma j * W.diff j) * (-1 + ∑ i, W.lap i)
  simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact ((W.spin_lap i j).symm.mul_right (flat_lap_diff_commute j i)).eq

theorem flat_X_parts : (flat n).H0 = WilsonEven n + kinetic n := by
  unfold WilsonFrame.H0 WilsonFrame.inc WilsonEven kinetic
  change -1 + ∑ i, ((flat n).lap i + (flat n).gamma i * (flat n).diff i) = _
  rw [Finset.sum_add_distrib, add_assoc]

theorem flat_X_normal : Commute ((flat n).H0) (star ((flat n).H0)) := by
  rw [flat_X_parts, star_add, WilsonEven_star, kinetic_star]
  unfold Commute SemiconjBy
  simp only [add_mul, mul_add, mul_neg, neg_mul, neg_neg]
  rw [WilsonEven_commute_kinetic.eq]
  abel


theorem normal_overlap {U : Config n} {β : ℝ} (hg : Magnetic.gaugeDensity β U ≠ 0) :
    star (Magnetic.overlap U) * Magnetic.overlap U =
    Magnetic.overlap U * star (Magnetic.overlap U) := by
  let W := frame U
  let S := polarity (Magnetic.wilsonH U)
  let V := W.chir * S
  obtain ⟨hS, hS2⟩ := Recon.Flux.fluxUnitary n β U hg
  have hs : star S = S := hS
  have hs2 : S * S = 1 := hS2
  have hv : star V * V = 1 := by
    unfold V
    rw [star_mul, W.chirSA, hs, mul_assoc, ← mul_assoc W.chir, W.chirSq, one_mul, hs2]
  have hv' : V * star V = 1 := by
    unfold V
    rw [star_mul, W.chirSA, hs, mul_assoc, ← mul_assoc S, hs2, one_mul, W.chirSq]
  have hD : Magnetic.overlap U = (1/2 : ℂ) • (1 + V) := rfl
  rw [hD, star_smul, star_add, star_one, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_comm]
  congr 2
  simp only [add_mul, one_mul, mul_add, mul_one, hv, hv']
  abel

end MagneticVacuum

#print axioms MagneticVacuum.WilsonEven_commute_kinetic
#print axioms MagneticVacuum.flat_X_parts
#print axioms MagneticVacuum.flat_X_normal
#print axioms MagneticVacuum.normal_overlap
