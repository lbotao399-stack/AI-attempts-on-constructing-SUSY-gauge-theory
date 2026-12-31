import SeaDisk.Functional
import SeaDisk.Fugacity
import BoundaryWords.ContactCost
import BoundaryWords.WeightedProduct

/-! Bound the global bare bilinear and its powers without requiring distances between the insertions. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}
open LatticeDag.Ordered
variable {w : List (Slot n)} {h : ℕ} {T : Obs n}

theorem raw_cost (m : ℝ) (x : Slot n) :
    weighted m (rawPair x) ≤ (Real.sqrt m)⁻¹ *
      ((Fintype.card (Slot n):ℝ) * (Real.sqrt m)⁻¹) := by
  unfold rawPair LatticeGap.row
  apply (weighted_mul _ _ _).trans
  rw [weighted_letter]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (weighted_sum _ _ _).trans
  calc
    _ ≤ ∑ _ : Slot n, (Real.sqrt m)⁻¹ := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [weighted_scale,weighted_letter]
      exact mul_le_of_le_one_left (by positivity) (charge_bound x y)
    _ = _ := by simp

theorem bilinear_cost (n : ℕ) [NeZero n] (m : ℝ) :
    weighted m (bilinear n) ≤ ((Fintype.card (Slot n):ℝ) * (Real.sqrt m)⁻¹)^2 := by
  rw [bilinear,weighted_scale]
  apply (mul_le_of_le_one_left (weighted_pos _ _) (by norm_num : ‖(2:ℂ)⁻¹‖ ≤ 1)).trans
  apply (weighted_sum _ _ _).trans
  apply (Finset.sum_le_sum fun x _ => raw_cost m x).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bilinear_powers (n : ℕ) [NeZero n] (m : ℝ) (j : ℕ) :
    weighted m (bilinear n ^ j) ≤ (((Fintype.card (Slot n):ℝ) * (Real.sqrt m)⁻¹)^2)^j := by
  induction j with
  | zero => simp only [pow_zero,weighted_one,le_rfl]
  | succ j ih =>
    rw [pow_succ,pow_succ _ j]
    exact (weighted_mul _ _ _).trans
      (mul_le_mul ih (bilinear_cost n m) (weighted_pos _ _) (by positivity))

#print axioms SeaDisk.raw_cost
#print axioms SeaDisk.bilinear_cost
#print axioms SeaDisk.bilinear_powers

end SeaDisk
end
