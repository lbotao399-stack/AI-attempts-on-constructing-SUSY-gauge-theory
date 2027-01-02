import JointBox.Charge

/-! Four lifted corner rotations cancel at the ends of the two ordered products. This works without injectivity of the periodic projection of the four corners. -/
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

open FrameComparison (product path)

theorem cross {A B C D x y z w : SU2} {k r : ℝ} (hk : 0 ≤ k)
    (ha : k * distance A (x*y⁻¹) ≤ 2*r) (hb : k * distance B (y*w⁻¹) ≤ 2*r)
    (hc : k * distance C (x*z⁻¹) ≤ 2*r) (hd : k * distance D (z*w⁻¹) ≤ 2*r) :
    k * distance (A*B) (C*D) ≤ 8*r := by
  have e := product A B (x*y⁻¹) (y*w⁻¹)
  have f := product C D (x*z⁻¹) (z*w⁻¹)
  rw [mul_assoc,inv_mul_cancel_left] at e f
  have h := AxialCopies.triangle (A*B) (x*w⁻¹) (C*D)
  rw [AxialCopies.reverse (x*w⁻¹)] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add e f)) hk).trans ?_
  simp only [mul_add]
  linarith only [ha,hb,hc,hd]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.cross
