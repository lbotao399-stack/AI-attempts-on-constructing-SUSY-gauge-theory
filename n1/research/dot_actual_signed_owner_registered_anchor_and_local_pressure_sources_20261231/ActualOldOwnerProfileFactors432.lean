import OriginalActualChosenSeedSector851
import OriginalActualGeneratedOwnerModulus851
import ActualOldOwnerPhysicalDetCount432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Literal actual original old owner profiles (10.10),(11.1),
broad real chart, retained normalized Haar ratio. Suppressed q
and inactive chart labels have no physical anchor; their numerical
extension is unit. No analytic continuation through Boolean tests.
Source-only. -/
noncomputable section
namespace XuGap
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualChosenSeedSector851 ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  NativeSchwartz
open scoped BigOperators

def actualOldOwnerHaarSincRatio432 (r:ℝ):ℝ:=
  if r=0 then 1 else (Real.sin r/r)^2

theorem actualOldOwnerHaarSincRatioBound432 (r:ℝ):
    0≤actualOldOwnerHaarSincRatio432 r ∧ actualOldOwnerHaarSincRatio432 r≤1:=by
  by_cases h:r=0
  · simp [actualOldOwnerHaarSincRatio432,h]
  · simp only [actualOldOwnerHaarSincRatio432,h,if_false]
    refine ⟨sq_nonneg _,?_⟩
    have h1:|Real.sin r/r|≤1:=by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h)).mpr (Real.abs_sin_le_abs _)
    nlinarith [abs_nonneg (Real.sin r/r),sq_abs (Real.sin r/r)]

abbrev ActualOldOwnerProfileKey432 (F B:Type)(n:ℕ):=
  F ⊕ (B ⊕ (Site n ⊕ (Link n ⊕ Link n)))

def actualOldOwnerProfileKind432 {F B:Type}{n:ℕ}:
    ActualOldOwnerProfileKey432 F B n→OriginalShortMandatoryKind851
  | .inl _=>.finePlaquettePartition
  | .inr (.inl _)=>.coarseNoisePartition
  | .inr (.inr (.inl _))=>.coverageTest
  | .inr (.inr (.inr (.inl _)))=>.broadChart
  | .inr (.inr (.inr (.inr _)))=>.regularHaarRatio

variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Same actual nonlinear Input X, actual chosen Sf/Sn and same
physical Q and raw U flag table. rlink is actual Euclidean norm of
the protected relative physical coordinate, not an independent
new chart variable; rho is the actual larger compact profile. -/
def actualOldOwnerProfileValue432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)(active:Link n→Bool)
    (rlink:Link n→ℝ):
    ActualOldOwnerProfileKey432 F B n→ℂ
  | .inl p=>if p∈Sf then largeProfile χ (δ*X.t) (chord (X.fineGroup p))
      else smallProfile χ (δ*X.t) (chord (X.fineGroup p))
  | .inr (.inl b)=>if b∈Sn then largeProfile χ (W*X.t) (chord (X.noiseGroup b))
      else smallProfile χ (W*X.t) (chord (X.noiseGroup b))
  | .inr (.inr (.inl x))=>if covered x then 1 else if bad x then 0 else 1
  | .inr (.inr (.inr (.inl e)))=>if active e then smallProfile χ (cchart*X.t) (rlink e) else 1
  | .inr (.inr (.inr (.inr e)))=>if active e then
      rho (rlink e)*actualOldOwnerHaarSincRatio432 (rlink e) else 1

/-- Exact original eligibility: all physical fine/noise locations,
q only outside actual selected K supports, chart/Haar only regular
coordinates. The numerical tests for suppressed q remain in the
complete support separately; empty anchors do not erase that read. -/
def actualOldOwnerProfileAnchors432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (L:ℕ)(covered:Site n→Bool)(active:Link n→Bool):
    ActualOldOwnerProfileKey432 F B n→Finset (NativeSite m)
  | .inl p=>physicalFineIncident X L p
  | .inr (.inl b)=>physicalNoiseIncident X b
  | .inr (.inr (.inl x))=>if covered x then ∅ else {nativeCenteredParent L x}
  | .inr (.inr (.inr (.inl e)))=>if active e then actualOldDetPhysicalAnchors432 L e else ∅
  | .inr (.inr (.inr (.inr e)))=>if active e then actualOldDetPhysicalAnchors432 L e else ∅

theorem actualOldOwnerProfileBound432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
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
        abs_of_nonneg (hh (rlink e)).1] using (hh (rlink e)).2
    · simp [actualOldOwnerProfileValue432,h]

end XuGap
#print axioms XuGap.actualOldOwnerProfileBound432
