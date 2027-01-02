import ActualExplicitFixedSymmetricRegionJan02
import ActualCorrectedIntrinsicRegionReplayJan02

/-! Actual nested dressed region choice decoder, no selected
outer or inner ordinal retained as the cross-sector identity.
This does not change the physical evaluator or introduce an
unfiltered numerical source. Native replay pending. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]

/-- The actual raw structural choice; the path matrices here
are the fixed inert master label banks. Coefficients of these
banks are never evaluated by this trace definition. -/
structure ActualIntrinsicDressedWordKeyJan02 (S G:PathMatrix F F) where
  bare:List (ActualOldSameBareDuhamelPath432 S)
  conjugation:List (SignedSlot F×ActualOldNumberAdExpPath432 G)
  tail:List (ActualOldNumberDuhamelPath432 G)

variable (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
variable {A S G:PathMatrix F F}
variable (us:∀i j,R.newest.Path i j≃S.Path i j)
variable (ug:∀i j,A.Path i j≃G.Path i j)

def actualIntrinsicDressedWordKeyJan02 (p:ActualOldDressedRegionChoice432 R J A):
    ActualIntrinsicDressedWordKeyJan02 S G where
  bare:=(R.terms.get p.rotationIndex).map (pullBareDuhamel us)
  conjugation:=List.ofFn (fun i=>( (p.conjugation i).1,
      pullNumberAd ug (p.conjugation i).2))
  tail:=p.numberTail.map (pullNumberDuhamel ug)

/-- Same physical raw output order from the structural key;
the full paths and branch decorations remain in the key. -/
def actualIntrinsicDressedRawJan02 (k:ActualIntrinsicDressedWordKeyJan02 S G):
    List (SignedSlot F):=
  k.conjugation.map Prod.fst++k.tail.flatMap (fun t=>[t.outL,t.outR])

theorem actualIntrinsicDressedRawExactJan02 (p:ActualOldDressedRegionChoice432 R J A):
    actualIntrinsicDressedRawJan02 (actualIntrinsicDressedWordKeyJan02 R J us ug p)=
      (List.ofFn (fun i=>(p.conjugation i).1))++
        (p.numberTail.flatMap fun q=>[q.outL,q.outR]) := by
  unfold actualIntrinsicDressedRawJan02 actualIntrinsicDressedWordKeyJan02
  rw [pullNumberDuhamelRaw]
  simp [List.map_ofFn,Function.comp_def]

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
