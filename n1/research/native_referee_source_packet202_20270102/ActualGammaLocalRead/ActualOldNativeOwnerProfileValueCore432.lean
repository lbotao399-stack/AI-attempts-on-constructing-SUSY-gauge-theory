import OriginalActualGeneratedSeedGeometry851
import OriginalActualChosenSeedSector851
import OriginalActualGeneratedOwnerModulus851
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
      exact (div_le_one (abs_pos.mpr h)).mpr (Real.abs_sin_le_abs)
    nlinarith [abs_nonneg (Real.sin r/r),sq_abs (Real.sin r/r)]

abbrev ActualOldOwnerProfileKey432 (F B:Type) (n:ℕ):=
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
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ) (δ W cchart:ℝ)
    (Sf:Finset F) (Sn:Finset B) (covered bad:Site n→Bool) (active:Link n→Bool)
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


-- Literal five original profile families. The needed local numeric
-- input is only its own actual registered physical raw group/flag/radius.
def actualOldNativeOwnerProfileInputAgree432
    (X Y:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (bad bad':Site n→Bool) (rlink rlink':Link n→ℝ):
    ActualOldOwnerProfileKey432 F B n→Prop
  | .inl p=>X.fineGroup p=Y.fineGroup p
  | .inr (.inl b)=>X.noiseGroup b=Y.noiseGroup b
  | .inr (.inr (.inl x))=>bad x=bad' x
  | .inr (.inr (.inr (.inl e)))=>rlink e=rlink' e
  | .inr (.inr (.inr (.inr e)))=>rlink e=rlink' e

theorem actualOldNativeOwnerProfileValueReadEq432
    (X Y:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ) (δ W cchart:ℝ)
    (Sf:Finset F) (Sn:Finset B) (covered bad bad':Site n→Bool) (active:Link n→Bool)
    (rlink rlink':Link n→ℝ)
    (ht:X.t=Y.t) (p:ActualOldOwnerProfileKey432 F B n)
    (hp:actualOldNativeOwnerProfileInputAgree432 X Y bad bad' rlink rlink' p):
    actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink p=
    actualOldOwnerProfileValue432 Y χ rho δ W cchart Sf Sn covered bad' active rlink' p:=by
  rcases p with p|b|x|e|e <;>
    simp only [actualOldNativeOwnerProfileInputAgree432,actualOldOwnerProfileValue432] at hp ⊢ <;>
    rw [hp] <;> try rw [ht]
end XuGap
end
#print axioms XuGap.actualOldOwnerHaarSincRatioBound432
#print axioms XuGap.actualOldNativeOwnerProfileValueReadEq432
