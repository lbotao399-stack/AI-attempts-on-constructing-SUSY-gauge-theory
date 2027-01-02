import ActualOldComparisonRawRegionOwnership432
import ActualOldCumulativeDressedDuhamelWords432
import ActualComparisonCanonicalCAR432
import OriginalActualWickSeparateComponent851
import OriginalActualWickCrossComponentSwap851

/-! Exact original comparison CAR subfactorization on a genuine
global branch component partition. Complete RAW region letters
(not surviving basis C) determine absence of cross half-CAR.
Every actual dressed region word is even: true rotation pairs,
one conjugated letter per rotation letter, and number-tail pairs.
The original ordered reverse region product can then be grouped
by genuine disconnected components without sign loss.
Source-only pending actual native dependency replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851
open XuGap.ActualWickSeparateComponent851 XuGap.ActualWickCrossComponentSwap851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]

theorem actualExplicitPairListEvenJan02 {A B:Type}(l:List A)(x y:A→B):
    Even (l.flatMap (fun a=>[x a,y a])).length:=by
  induction l with
  | nil=>exact ⟨0,rfl⟩
  | cons a l ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    exact (show Even (2:ℕ) by decide).add ih

variable (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
variable {A1 A0:PathMatrix F F}
variable (shape:∀i j,A1.Path i j≃A0.Path i j)
variable (r1:ActualPathReadRegistry432 A1 Read)(r0:ActualPathReadRegistry432 A0 Read)
variable (p:ActualOldDressedRegionChoice432 R J A1)

theorem actualExplicitRotationWordEvenJan02(i:Fin R.terms.length):
    Even (actualOldRotationChosenReadWord432 R J i).term.2.length:=by
  change Even ((R.terms.get i).flatMap (fun q=>[q.outL,q.outR])).length
  exact actualExplicitPairListEvenJan02 _ _ _

theorem actualExplicitDressedRegionWordEvenJan02:
    Even (actualOldDressedRegionWord432 shape r1 r0 R J p).term.2.length:=by
  unfold actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432 actualComparisonTermJoin432
    actualOldConjugatedRotationWord432 actualOldNumberDuhamelWord432
  simp only [List.length_append,List.length_ofFn]
  exact (actualExplicitRotationWordEvenJan02 R J p.rotationIndex).add
    (actualExplicitPairListEvenJan02 p.numberTail _ _)

/-- Comparison half-CAR is supported ONLY on the same underlying
physical signed coordinate. Raw-site separation of two components
is stronger and hence sufficient. This does not claim physical
covariance vanishes between distinct components. -/
theorem actualExplicitComparisonHalfCARZeroJan02 (i j:SignedSlot F)
    (h:actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    actualComparisonHalfCAR i j=0:=by
  cases i <;> cases j <;> simp_all [actualOldComparisonUnderlyingCoord432,actualComparisonHalfCAR]

/-- Exact original comparison symbol on separated RAW words.
Only comparison half-CAR vanishes across the split, by its
literal same-coordinate definition. -/
theorem actualExplicitComparisonSeparatedSymbolJan02(a b:List (SignedSlot F))
    (hc:∀i∈a,∀j∈b,actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    actualComparisonCanonicalSymbol (a++b)=
      actualComparisonCanonicalSymbol a*actualComparisonCanonicalSymbol b:=by
  simp_rw [actualComparisonCanonicalSymbol_exact]
  exact actualWickSeparateSuffix (signedBasis (SignedSlot F))
    (signedContraction (SignedSlot F) actualComparisonHalfCAR)
    actualComparisonHalfCAR (actualSignedContractionRead _)
    a b (fun i hi j hj=>actualExplicitComparisonHalfCARZeroJan02 i j (hc i hi j hj))

/-- Exact sign-one swap of two true even comparison blocks
with cross half-CAR excluded by complete raw-letter supports. -/
theorem actualExplicitComparisonEvenBlockSwapJan02(a b t:List (SignedSlot F))
    (ha:Even a.length)
    (hc:∀i∈a,∀j∈b,actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    actualComparisonCanonicalSymbol (a++b++t)=
      actualComparisonCanonicalSymbol (b++a++t):=by
  let u:=signedBasis (SignedSlot F)
  let d:=signedContraction (SignedSlot F) actualComparisonHalfCAR
  have hap:∀w:List (SignedSlot F),
      actualApplyWord u d w 1=actualWickState u d w:=by
    intro w
    induction w with
    | nil=>rfl
    | cons i w ih=>simp [actualApplyWord,actualApplyLetter,actualWickState,ih]
  have append:∀l w:List (SignedSlot F),∀v,
      actualApplyWord u d (l++w) v=
      actualApplyWord u d l (actualApplyWord u d w v):=by
    intro l w v
    induction l with
    | nil=>rfl
    | cons i l ih=>simp [actualApplyWord,ih]
  simp_rw [actualComparisonCanonicalSymbol_exact,←hap,append]
  exact actualEvenComponentSwap u d a b (actualApplyWord u d t 1) ha
    (fun i hi j hj=>⟨by rw [actualSignedContractionRead]
                          exact actualExplicitComparisonHalfCARZeroJan02 i j (hc i hi j hj),
                      by rw [actualSignedContractionRead]
                         exact actualExplicitComparisonHalfCARZeroJan02 j i (hc i hi j hj).symm⟩)

end Step17Source.Occupied.Marked
