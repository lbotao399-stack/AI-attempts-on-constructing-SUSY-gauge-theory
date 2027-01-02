import AxialCopies.Chord

/-! The normalized fundamental chord is invariant under conjugation, inversion and cyclic change of basepoint. No factor depends on the number of letters. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open scoped Matrix.Norms.L2Operator

theorem left_iso (g u v : SU2) : distance (g*u) (g*v) = distance u v := by
  refine le_antisymm (left _ _ _) ?_
  simpa only [inv_mul_cancel_left] using left g⁻¹ (g*u) (g*v)

theorem right_iso (g u v : SU2) : distance (u*g) (v*g) = distance u v := by
  refine le_antisymm (right _ _ _) ?_
  simpa only [mul_inv_cancel_right] using right g⁻¹ (u*g) (v*g)

theorem distance_one (g : SU2) : distance g 1 = chord g := by
  rw [distance,fund_one,norm_sub_rev,fundamentalChordNorm]

theorem unit_chord : chord 1 = 0 := by
  rw [← distance_one,distance,sub_self,norm_zero]

theorem flip_chord (g : SU2) : chord g⁻¹ = chord g := by
  rw [← distance_one,← left_iso g,mul_inv_cancel,mul_one,reverse,distance_one]

theorem conjugate (g u : SU2) : chord (g*u*g⁻¹) = chord u := by
  rw [relative,← left_iso g⁻¹,inv_mul_cancel_left,inv_mul_cancel,distance_one]

theorem cyclic (g u : SU2) : chord (g*u) = chord (u*g) := by
  rw [← conjugate g (u*g),← mul_assoc,mul_inv_cancel_right]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.left_iso
#print axioms XuGap.AxialCopies.right_iso
#print axioms XuGap.AxialCopies.distance_one
#print axioms XuGap.AxialCopies.unit_chord
#print axioms XuGap.AxialCopies.flip_chord
#print axioms XuGap.AxialCopies.conjugate
#print axioms XuGap.AxialCopies.cyclic
