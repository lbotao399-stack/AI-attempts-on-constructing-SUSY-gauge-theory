import ActualOldNativeOwnerProfileValueCore432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.NativeSchwartz
noncomputable section
variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeOwnerFullProfileBound432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)(active:Link n→Bool)
    (rlink:Link n→ℝ)(hχ:∀x,0≤χ x∧χ x≤1)(hρ:∀x,0≤rho x∧rho x≤1)
    (l:ActualOldOwnerProfileKey432 F B n):
    ‖actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink l‖≤1:=by
  have hs (a r:ℝ):0≤smallProfile χ a r ∧ smallProfile χ a r≤1:=hχ _
  have hl (a r:ℝ):0≤largeProfile χ a r ∧ largeProfile χ a r≤1:=by
    unfold largeProfile
    exact ⟨by linarith [(hs a r).2],by linarith [(hs a r).1]⟩
  have hh (r:ℝ):0≤rho r*actualOldOwnerHaarSincRatio432 r ∧
      rho r*actualOldOwnerHaarSincRatio432 r≤1:=by
    have h:=actualOldOwnerHaarSincRatioBound432 r
    exact ⟨mul_nonneg (hρ r).1 h.1,by
      exact (mul_le_mul (hρ r).2 h.2 h.1 (by norm_num)).trans (by norm_num)⟩
  rcases l with p|b|x|e|e
  · by_cases h:p∈Sf
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hl (δ*X.t) (chord (X.fineGroup p))).1] using
        (hl (δ*X.t) (chord (X.fineGroup p))).2
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (δ*X.t) (chord (X.fineGroup p))).1] using
        (hs (δ*X.t) (chord (X.fineGroup p))).2
  · by_cases h:b∈Sn
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hl (W*X.t) (chord (X.noiseGroup b))).1] using
        (hl (W*X.t) (chord (X.noiseGroup b))).2
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (W*X.t) (chord (X.noiseGroup b))).1] using
        (hs (W*X.t) (chord (X.noiseGroup b))).2
  · simp only [actualOldOwnerProfileValue432]
    split <;> simp
    split <;> simp
  · by_cases h:active e
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hs (cchart*X.t) (rlink e)).1] using (hs (cchart*X.t) (rlink e)).2
    · simp [actualOldOwnerProfileValue432,h]
  · by_cases h:active e
    · simpa [actualOldOwnerProfileValue432,h,Complex.norm_real,
        abs_of_nonneg (hρ (rlink e)).1,
        abs_of_nonneg (actualOldOwnerHaarSincRatioBound432 (rlink e)).1] using (hh (rlink e)).2
    · simp [actualOldOwnerProfileValue432,h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFullProfileBound432
