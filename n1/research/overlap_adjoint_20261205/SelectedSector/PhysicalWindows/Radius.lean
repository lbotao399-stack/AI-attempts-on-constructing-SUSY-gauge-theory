import PhysicalWindows.Exterior
import WindowJets.Floor

/-! A period-independent numerical threshold for the covariance floor. The threshold uses the undifferentiated resolvent, never the derivative budget. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
variable {ρ σ μ M P Q r : ℝ}


def threshold (σ M P B : ℝ) := max 100 ((25/σ)*Real.log (1+2*M*(B*(P*B))))

theorem threshold_le {B : ℝ} (h : threshold σ M P B ≤ r) : 100 ≤ r :=
  (le_max_left _ _).trans h

theorem threshold_bound {B : ℝ} (hs : 0 < σ) (hm : 0 < M) (hp : 0 ≤ P)
    (hb : 0 ≤ B) (h : threshold σ M P B ≤ r) :
    discrepancy σ (r/25) P B ≤ 1/(2*M) := by
  have e : Real.log (1+2*M*(B*(P*B))) ≤ σ*(r/25) := by
    have q := (le_max_right _ _).trans h
    rw [div_mul_eq_mul_div,div_le_iff₀ hs] at q
    linarith
  have a := (Real.log_le_iff_le_exp (by positivity : 0 < 1+2*M*(B*(P*B)))).mp e
  have s : (2*M)*(B*(P*B)) ≤ Real.exp (σ*(r/25)) := by linarith
  unfold discrepancy loss
  rw [neg_mul,Real.exp_neg,le_div_iff₀ (by positivity)]
  rw [show B * ((Real.exp (σ*(r/25)))⁻¹*(P*B)) * (2*M) =
      (2*M)*(B*(P*B)) / Real.exp (σ*(r/25)) by rw [div_eq_mul_inv]; ring]
  exact (div_le_one (Real.exp_pos _)).mpr s

theorem bound_width {B y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : discrepancy σ (r/25) P B ≤ 1/(2*M)) :
    y/z * ceiling σ (r/25) P B ≤ y/z*(B+1/(2*M)) :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (div_nonneg hy.le hz.le)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.threshold
#print axioms XuGap.PhysicalWindows.threshold_le
#print axioms XuGap.PhysicalWindows.threshold_bound
#print axioms XuGap.PhysicalWindows.bound_width
