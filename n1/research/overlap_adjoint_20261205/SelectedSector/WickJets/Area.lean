import WickJets.Subtraction

/-! A marked plaquette difference can use a larger rate with the original area times curvature envelope. Length zero is dealt with at the level of the whole function. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
open scoped Matrix.Norms.L2Operator
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} [NeZero n] {u : E} {D α β δ : ℝ} {U : Ω → Config n}
variable {B : ℝ} (hd : 0 ≤ D) (le : D ≤ B) (paid : D ≤ B*δ)

include hd paid in
theorem area_price (v w : LiftVector) (f g : ℂ) (hv : steps v ≠ 0) (hw : steps w ≠ 0) :
    D*(steps v+steps w)*(‖f*g‖*(1+1)) ≤
      B*(steps v+steps w)*(2*δ*(‖f‖*steps v)*(‖g‖*steps w)) := by
  have pos (r : LiftVector) (h : steps r ≠ 0) : 1 ≤ steps r := by
    unfold steps at *
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h)
  have h₁ : D ≤ B*δ*(steps v*steps w) := paid.trans
    (le_mul_of_one_le_right (hd.trans paid) (one_le_mul_of_one_le_of_one_le (pos v hv) (pos w hw)))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg
    (add_nonneg (steps_nn v) (steps_nn w)) (show 0 ≤ ‖f*g‖*(1+1) by positivity))
  rw [norm_mul] at h₂ ⊢
  linarith only [h₂]

variable (V : Links U K u D) (weak : ∀ a, WeakChart (fun z => V.field z a) δ)

include hd le paid weak in
theorem Links.curvature (z : Ω) (a : E) (x : Site n) (v w : LiftVector) (f g : ℂ) (i j : Fin 3) :
    priced K a (B*(steps v+steps w)) (2*δ*(‖f‖*steps v)*(‖g‖*steps w))
      (fun t => actualProductDefect (V.field z t) x v w f g i j) := by
  have pos := add_nonneg (steps_nn v) (steps_nn w)
  have value (t : E) :
      ‖actualProductDefect (V.field z t) x v w f g i j‖ ≤
        2*δ*(‖f‖*steps v)*(‖g‖*steps w) :=
    product_price _ _ _ _ _ _ _ _ (weak t).nn ((weak t).bound z)
  by_cases hv : steps v = 0
  · simp only [hv,mul_zero,zero_mul] at value ⊢
    exact priced.vanish _ _ _ value
  by_cases hw : steps w = 0
  · simp only [hw,mul_zero] at value ⊢
    exact priced.vanish _ _ _ value
  exact (V.difference z a x hd v w f g i j).shrink (value a)
    (mul_nonneg hd pos) (mul_le_mul_of_nonneg_right le pos) (area_price hd paid v w f g hv hw)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.area_price
#print axioms XuGap.WickJets.Links.curvature
