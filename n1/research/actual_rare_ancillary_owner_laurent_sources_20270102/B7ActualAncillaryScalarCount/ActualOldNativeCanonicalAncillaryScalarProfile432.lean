import ActualOldOwnerHaarDeficit432
import ActualOldNativeHaarGaussianConstant432
import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeRawReverseLikelihoodBoundUnconditional432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Same literal SU2 normalized Pauli frozen Gaussian scalar and same
native original mandatory profiles. Exact hsg, hfactor and hLikelihood
caps before any finite physical period; no changing owner law. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section

theorem actualOldNativeHaarGaussianOwnerSg432(y:ℝ)(hy:0<y):
    (actualOldNativeHaarGaussianConstant432 y:ℂ)=
      actualOldOwnerChartSg432 (1/(2*Real.pi^2)) (Real.sqrt y)⁻¹:=by
  rw [actualOldOwnerChartSgGaussian432 (1/(2*Real.pi^2)) (Real.sqrt y)⁻¹ (by positivity) (by positivity)]
  rw [actualOldNativeHaarGaussianConstantExact432]
  norm_cast
  ring

theorem actualOldNativeHaarGaussianOwnerBound432(y:ℝ)(hy:1≤y):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let G:=actualOldOwnerChartG432 (1/(2*Real.pi^2)) g
    0≤G ∧ ‖(actualOldNativeHaarGaussianConstant432 y:ℂ)⁻¹‖≤Real.exp G:=by
  intro g G
  have hy0:0<y:=by linarith
  have hg:0<g:=by dsimp [g]; positivity
  have hg1:g≤1:=by
    dsimp [g]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by simpa using hy))
  rw [actualOldNativeHaarGaussianOwnerSg432 y hy0]
  exact actualOldOwnerChartSgBound432 (1/(2*Real.pi^2)) g (by positivity) hg hg1

theorem actualOldNativeOwnerHaarSincRatioBound432 (r:ℝ):
    0≤actualOldNativeOwnerHaarSincRatio432 r ∧ actualOldNativeOwnerHaarSincRatio432 r≤1:=by
  by_cases h:r=0
  · simp [actualOldNativeOwnerHaarSincRatio432,h]
  · simp only [actualOldNativeOwnerHaarSincRatio432,h,if_false]
    refine ⟨sq_nonneg _,?_⟩
    have h1:|Real.sin r/r|≤1:=by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h)).mpr Real.abs_sin_le_abs
    nlinarith [abs_nonneg (Real.sin r/r),sq_abs (Real.sin r/r)]


variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeOwnerFullProfileBound432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)(active:Link n→Bool)
    (rlink:Link n→ℝ)(hχ:∀x,0≤χ x∧χ x≤1)(hρ:∀x,0≤rho x∧rho x≤1)
    (l:ActualOldNativeOwnerProfileKey432 F B n):
    ‖actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink l‖≤1:=by
  have hs (a r:ℝ):0≤smallProfile χ a r ∧ smallProfile χ a r≤1:=hχ _
  have hl (a r:ℝ):0≤largeProfile χ a r ∧ largeProfile χ a r≤1:=by
    unfold largeProfile
    exact ⟨by linarith [(hs a r).2],by linarith [(hs a r).1]⟩
  have hh (r:ℝ):0≤rho r*actualOldNativeOwnerHaarSincRatio432 r ∧
      rho r*actualOldNativeOwnerHaarSincRatio432 r≤1:=by
    have h:=actualOldNativeOwnerHaarSincRatioBound432 r
    exact ⟨mul_nonneg (hρ r).1 h.1,by
      exact (mul_le_mul (hρ r).2 h.2 h.1 (by norm_num)).trans (by norm_num)⟩
  rcases l with p|b|x|e|e
  · by_cases h:p∈Sf
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hl (δ*X.t) (chord (X.fineGroup p))).1] using
        (hl (δ*X.t) (chord (X.fineGroup p))).2
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (δ*X.t) (chord (X.fineGroup p))).1] using
        (hs (δ*X.t) (chord (X.fineGroup p))).2
  · by_cases h:b∈Sn
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hl (W*X.t) (chord (X.noiseGroup b))).1] using
        (hl (W*X.t) (chord (X.noiseGroup b))).2
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (W*X.t) (chord (X.noiseGroup b))).1] using
        (hs (W*X.t) (chord (X.noiseGroup b))).2
  · simp only [actualOldNativeOwnerProfileValue432]
    split <;> simp
    split <;> simp
  · by_cases h:active e
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (cchart*X.t) (rlink e)).1] using (hs (cchart*X.t) (rlink e)).2
    · simp [actualOldNativeOwnerProfileValue432,h]
  · by_cases h:active e
    · simpa [actualOldNativeOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hρ (rlink e)).1,
        abs_of_nonneg (actualOldNativeOwnerHaarSincRatioBound432 (rlink e)).1] using (hh (rlink e)).2
    · simp [actualOldNativeOwnerProfileValue432,h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianOwnerSg432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianOwnerBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerHaarSincRatioBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFullProfileBound432
