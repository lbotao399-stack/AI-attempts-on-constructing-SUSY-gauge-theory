import NativeTags.Remainder

/-! The triple product has one factor of each relative displacement. Pay half of the squared pair distance once and keep the energy times the squared pivot distance. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851
open scoped Matrix Matrix.Norms.L2Operator

open AxialCopies (distance relative distance_one)
open ActualNativeAdjointPathLipschitz851 (fundamentalChordNorm)

theorem error (p q u : SU2) :
    |errorTerm p q u| ≤ chord (p*q⁻¹)*chord u*chord q := by
  refine (scalar_norm _).trans ((norm_mul_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [relative,distance,norm_sub_rev (fundamental u),norm_sub_rev (fundamental q⁻¹),
    fundamentalChordNorm,fundamentalChordNorm,chordInv]

theorem gap (p q u : SU2) :
    chord (p*q⁻¹)^2 / 2 ≤
      (chord (p*u*q⁻¹)^2 - chord u^2) -
      (chord (p*u)^2 - chord (q*u)^2) +
      (chord p^2 - chord q^2) + 2*chord u^2*chord q^2 := by
  rw [increment]
  nlinarith only [le_trans (le_abs_self _) (error p q u),
    sq_nonneg (chord (p*q⁻¹) - 2 * chord u * chord q)]

theorem competitor (p q u v : SU2) (δ : ℝ) (hu : chord u ≤ δ) (hv : chord v ≤ δ) :
    chord (p*u*q⁻¹)^2 ≤ 2*chord (p*v*q⁻¹)^2 + 8*δ^2 := by
  have e : p*u*q⁻¹ = (p*v*q⁻¹) * (q * (v⁻¹*u) * q⁻¹) := by group
  have t := nativeChordMul (p*v*q⁻¹) (q * (v⁻¹*u) * q⁻¹)
  rw [← e,chordConj] at t
  have f := nativeChordMul v⁻¹ u
  rw [chordInv] at f
  have x : chord (p*u*q⁻¹) ≤ chord (p*v*q⁻¹) + 2*δ := by linarith
  have y := pow_le_pow_left₀ (show 0 ≤ chord (p*u*q⁻¹) from Real.sqrt_nonneg _) x 2
  nlinarith only [y,sq_nonneg (chord (p*v*q⁻¹) - 2*δ)]

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.error
#print axioms XuGap.NativeTags.gap
#print axioms XuGap.NativeTags.competitor
