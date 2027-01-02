import JointBox.Around

/-! Substitute the containing axial comparison. Separate the exact finite coefficient from its dimensionless bound uniform in the block length. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open AxialSupply (Box lift site room up rise stay)
open PatchPaths (edge links edge_nonneg links_nonneg)
open AxialCopies (distance relative left_iso right_iso)
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {p q : ℕ}
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)

variable (step : ActualOrdinaryHistoryStep) (Cn : ℝ)

def coefficient (P : ℕ) :=
  2 * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ) * (Cn + 4*(P:ℝ)) +
    (step.L:ℝ)*P

theorem charge_bound {P : ℕ} {g : Box P → SU2}
    (hg : links (actualOldNativeT0Radius432 step.L step.J) b U g ≤
      (P:ℝ) * AxialSupply.curvature (actualOldNativeT0Radius432 step.L step.J) b U P) :
    charge step Cn b U g ≤ coefficient step Cn P *
      AxialSupply.curvature (actualOldNativeT0Radius432 step.L step.J) b U P := by
  unfold charge budget coefficient
  dsimp only
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg
      (by norm_num : (0:ℝ) ≤ 4))) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))) (le_of_eq ?_)
  ring

def factor (J : ℕ) (K : ℝ) :=
  2 * (2*(J:ℝ)+7) * (K*(2*J+7) + 4*(2*J+9)) + (2*J+9)

theorem scaled {K : ℝ} (hn : 0 ≤ Cn) (hk : 0 ≤ K)
    (h : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ)) :
    coefficient step Cn (2*actualOldNativeT0Radius432 step.L step.J+1+2*step.L) ≤
      factor step.J K * (step.L:ℝ)^2 := by
  have hp : ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ) ≤
      (2*(step.J:ℝ)+7)*step.L := by
    have a : (1:ℝ) ≤ step.L := by exact_mod_cast step.hL
    unfold actualOldNativeT0Radius432
    push_cast
    linarith
  have hP : ((2*actualOldNativeT0Radius432 step.L step.J+1+2*step.L:ℕ):ℝ) ≤
      (2*(step.J:ℝ)+9)*step.L := by
    push_cast at hp ⊢
    linarith
  have e := h.trans (mul_le_mul_of_nonneg_left hp hk)
  unfold coefficient factor
  refine le_trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add e (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 4)))
      (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg step.L))) (le_of_eq ?_)
  ring

end
end XuGap.JointBox
#print axioms XuGap.JointBox.coefficient
#print axioms XuGap.JointBox.charge_bound
#print axioms XuGap.JointBox.factor
#print axioms XuGap.JointBox.scaled
