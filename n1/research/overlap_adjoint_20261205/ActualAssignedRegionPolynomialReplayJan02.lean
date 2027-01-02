import ActualOldCumulativeDressedDuhamelWords432
import ActualOldSameBareDuhamelPath432
import ActualExplicitFixedSymmetricRegionJan02

/-! Exact selected original regional Duhamel coefficient functions
on the fixed literal kept path subtype. Each selected quadratic
leaf is read at its true newest/older stage; no all-bank numerical
equality is assumed. Both ad chains retain one simplex time and all
original CAR/P4/sign/factorial data. Source candidate. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open scoped BigOperators Matrix
noncomputable section
variable {F:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable (B:PathMatrix F F)
abbrev actualRegionPathCoefficientsJan02:=∀i j,B.Path i j→ℂ
def actualRegionFixedNumericBankJan02(f:actualRegionPathCoefficientsJan02 B):PathMatrix F F:=
  {B with coef:=f}
variable (u u' v v':actualRegionPathCoefficientsJan02 B)(J:Matrix F F ℂ)
local notation "U"=>actualRegionFixedNumericBankJan02 B u
local notation "U'"=>actualRegionFixedNumericBankJan02 B u'
local notation "V"=>actualRegionFixedNumericBankJan02 B v
local notation "V'"=>actualRegionFixedNumericBankJan02 B v'
local notation "sh"=>fun i j=>Equiv.refl (B.Path i j)

theorem actualRegionSignQuadReplayJan02(q:ActualOldSameBareQuadPath432 B)
    (h:u q.term.2.1 q.mid q.path=u' q.term.2.1 q.mid q.path):
    actualOldSameBareQuadCoeff432 (A:=U) J (pullBareQuad sh q)=
      actualOldSameBareQuadCoeff432 (A:=U') J (pullBareQuad sh q):=by
  simp only [actualOldSameBareQuadCoeff432,pullBareQuad,Equiv.refl_apply,actualRegionFixedNumericBankJan02,h]

theorem actualRegionSignAdReplayJan02(out input:SignedSlot F)
    (p:ActualOldSameBareAdExpPath432 B)
    (h:∀i:Fin p.degree,let q:=(p.steps i).quad
      u q.term.2.1 q.mid q.path=u' q.term.2.1 q.mid q.path)(t:ℝ):
    actualOldSameBareAdExpCoeff432 (A:=U) J out input (pullBareAd sh p) t=
      actualOldSameBareAdExpCoeff432 (A:=U') J out input (pullBareAd sh p) t:=by
  classical
  simp only [actualOldSameBareAdExpCoeff432,pullBareAd,pullBareAdStep]
  split
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold actualOldSameBareAdStepCoeff432
    rw [actualRegionSignQuadReplayJan02 B u u' J (p.steps i).quad (h i)]
  · rfl

theorem actualRegionSignDuhamelReplayJan02(p:ActualOldSameBareDuhamelPath432 B)
    (hN:u p.delta.term.2.1 p.delta.mid p.delta.path=
      u' p.delta.term.2.1 p.delta.mid p.delta.path)
    (hO:v p.delta.term.2.1 p.delta.mid p.delta.path=
      v' p.delta.term.2.1 p.delta.mid p.delta.path)
    (hL:∀i:Fin p.adL.degree,let q:=(p.adL.steps i).quad
      u q.term.2.1 q.mid q.path=u' q.term.2.1 q.mid q.path)
    (hR:∀i:Fin p.adR.degree,let q:=(p.adR.steps i).quad
      u q.term.2.1 q.mid q.path=u' q.term.2.1 q.mid q.path):
    actualOldSameBareDuhamelCoeff432 U V sh J (pullBareDuhamel sh p)=
      actualOldSameBareDuhamelCoeff432 U' V' sh J (pullBareDuhamel sh p):=by
  funext t
  -- Both selected pulled path records have the same original
  -- slots, right/left CAR branch, degree, and literal leaf indices.
  simp [actualOldSameBareDuhamelCoeff432,actualOldSameBareQuadDelta432,
    actualOldSameBareQuadRelabel432,actualOldSameBareQuadCoeff432,
    actualOldSameBareQuadSlots432,actualOldSameBareAdExpCoeff432,
    actualOldSameBareAdStepCoeff432,pullBareDuhamel,pullBareAd,pullBareAdStep,
    pullBareQuad,actualRegionFixedNumericBankJan02,hN,hO,hL,hR]


theorem actualRegionNumberAdReplayJan02(out input:SignedSlot F)
    (p:ActualOldNumberAdExpPath432 B)
    (h:∀i:Fin p.degree,let q:=(p.steps i).quad
      u q.create q.remove q.path=u' q.create q.remove q.path)(t:ℝ):
    actualOldNumberAdExpCoeff432 (A:=U) out input (pullNumberAd sh p) t=
      actualOldNumberAdExpCoeff432 (A:=U') out input (pullNumberAd sh p) t:=by
  classical
  simp only [actualOldNumberAdExpCoeff432,pullNumberAd,pullNumberStep]
  split
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [actualOldNumberAdStepCoeff432,actualOldNumberQuadCoeff432,
      actualRegionFixedNumericBankJan02,pullNumberQuad,actualOldNumberQuadPull432,Equiv.refl_apply,h i]
  · rfl

theorem actualRegionNumberDuhamelReplayJan02(p:ActualOldNumberDuhamelPath432 B)
    (hN:u p.delta.create p.delta.remove p.delta.path=
      u' p.delta.create p.delta.remove p.delta.path)
    (hO:v p.delta.create p.delta.remove p.delta.path=
      v' p.delta.create p.delta.remove p.delta.path)
    (hL:∀i:Fin p.adL.degree,let q:=(p.adL.steps i).quad
      u q.create q.remove q.path=u' q.create q.remove q.path)
    (hR:∀i:Fin p.adR.degree,let q:=(p.adR.steps i).quad
      u q.create q.remove q.path=u' q.create q.remove q.path):
    actualOldNumberDuhamelCoeff432 (A1:=U)(A0:=V) sh (pullNumberDuhamel sh p)=
      actualOldNumberDuhamelCoeff432 (A1:=U')(A0:=V') sh (pullNumberDuhamel sh p):=by
  funext t
  simp [actualOldNumberDuhamelCoeff432,actualOldNumberQuadCoeff432,
    actualOldNumberQuadPull432,ActualOldNumberQuadPath432.slots,
    actualOldNumberAdExpCoeff432,actualOldNumberAdStepCoeff432,
    pullNumberDuhamel,pullNumberAd,pullNumberStep,pullNumberQuad,
    actualRegionFixedNumericBankJan02,hN,hO,hL,hR]

/-- Original rotation term compares the list of its actual selected
Duhamel coefficient functions. No separable replacement of its
ordered simplex. Exact same signed raw slots/P4 selection. -/
theorem actualRegionSignTermReplayJan02(p:List (ActualOldSameBareDuhamelPath432 B))
    (h:∀q∈p,actualOldSameBareDuhamelCoeff432 U V sh J (pullBareDuhamel sh q)=
      actualOldSameBareDuhamelCoeff432 U' V' sh J (pullBareDuhamel sh q)):
    actualOldSameBareDuhamelTerm432 U V sh J (p.map (pullBareDuhamel sh))=
      actualOldSameBareDuhamelTerm432 U' V' sh J (p.map (pullBareDuhamel sh)):=by
  unfold actualOldSameBareDuhamelTerm432
  simp only [List.map_map,List.flatMap_map,Function.comp_def,pullBareDuhamelRaw]
  rw [List.map_congr_left h]

end
end Step17Source.Occupied.Marked
