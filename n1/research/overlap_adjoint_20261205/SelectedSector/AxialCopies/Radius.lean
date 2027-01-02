import AxialCopies.Isometry
import PatchGap.Nearest

/-! A normalized quaternion is at most twice the distance of its unnormalized matrix from the identity in the fundamental operator norm. There is no denominator loss. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open PatchGap (normalize squared normRadius)
open scoped Matrix.Norms.L2Operator

def norm₂ (M : Mat2) := ‖M‖

theorem norm₂_nn (M : Mat2) : 0 ≤ norm₂ M := norm_nonneg _

theorem norm₂_cont : Continuous norm₂ := continuous_norm

theorem norm₂_scale (x : ℝ) (M : Mat2) : norm₂ (x • M) = |x| * norm₂ M := by
  rw [norm₂,norm_smul,Real.norm_eq_abs,norm₂]

theorem radius_distance {M : Mat2} {g : SU2} (h : 0 < squared M)
    (e : fundamental g = normalize M) :
    chord g ≤ 2*norm₂ (M-1) := by
  have r := (PatchGap.radius_pos h).le
  have q : normRadius M • fundamental g = M := by rw [e,PatchGap.undo_norm h]
  have m : ‖M‖ = normRadius M := by
    calc
      _ = ‖normRadius M • fundamental g‖ := congrArg norm q.symm
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r,fund_norm_one,mul_one]
  have f : ‖M - fundamental g‖ = |normRadius M-1| := by
    calc
      _ = ‖(normRadius M-1) • fundamental g‖ := by rw [sub_smul,q,one_smul]
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,fund_norm_one,mul_one]
  have d := abs_norm_sub_norm_le M (1:Mat2)
  rw [m,norm_one] at d
  rw [← distance_one,distance,fund_one,two_mul,norm₂]
  have t := dist_triangle (fundamental g) M 1
  simp only [dist_eq_norm] at t
  exact t.trans (add_le_add (by rw [norm_sub_rev,f]; exact d) le_rfl)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.norm₂
#print axioms XuGap.AxialCopies.norm₂_nn
#print axioms XuGap.AxialCopies.norm₂_cont
#print axioms XuGap.AxialCopies.norm₂_scale
#print axioms XuGap.AxialCopies.radius_distance
