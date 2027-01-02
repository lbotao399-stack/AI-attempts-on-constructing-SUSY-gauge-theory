import GroupedPaths.RouteArea

/-! True canonical product after the intermediate color sum. The antiperiodic signs coincide by the lifted edit chain, with no flat-holonomy assumption. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n : ℕ} [NeZero n]

theorem crossing_price (U : Config n) (x : Site n) (z w : LiftVector) (f g : ℂ)
    (i j : Fin 3) (δ : ℝ) (weak : ∀ y k l, ‖plaquette U y k l-1‖ ≤ δ) :
    ‖actualProductDefect U x z w f g i j‖ ≤
      ‖f*g‖ * (2*((crossings z w [0,1,2,3] : ℝ)*δ)) := by
  obtain ⟨t,ht⟩ := sort_lifts z w
  have h := chainChord_cap U x δ weak t
  rw [ht] at h
  unfold actualProductDefect actualRouteEntry
  rw [sameLiftSeam x _ _ (actualCanonicalProductSameLift z w), ← mul_sub]
  simp only [norm_mul,seamNorm,one_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg f) (norm_nonneg g))
  let u := signedTransport U x (canonicalRoute z ++ canonicalRoute w)
  let v := signedTransport U x (canonicalRoute (z+w))
  exact (actualAdjointEntryChord u v i j).trans
    (mul_le_mul_of_nonneg_left ((normalizedLeFrob u v).trans h) (by norm_num))

theorem product_price (U : Config n) (x : Site n) (z w : LiftVector) (f g : ℂ)
    (i j : Fin 3) {δ : ℝ} (hd : 0 ≤ δ) (weak : ∀ y k l, ‖plaquette U y k l-1‖ ≤ δ) :
    ‖actualProductDefect U x z w f g i j‖ ≤ 2*δ*
      (‖f‖*(canonicalRoute z).length)*(‖g‖*(canonicalRoute w).length) := by
  have h := crossings_le z w [0,1,2,3]
  rw [axes_eq, axes_eq] at h
  refine (crossing_price U x z w f g i j δ weak).trans ?_
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hd) (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg (f*g))
  rw [norm_mul, Nat.cast_mul] at he
  rw [norm_mul]
  exact he.trans_eq (by ring)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.crossing_price
#print axioms XuGap.GroupedPaths.product_price
