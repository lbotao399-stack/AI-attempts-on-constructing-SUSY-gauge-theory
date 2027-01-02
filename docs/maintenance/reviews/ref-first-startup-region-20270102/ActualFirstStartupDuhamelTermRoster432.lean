import ActualFirstMixedStartupHybridRegion432
import OriginalActualCompletePathMatrix948

/-! Complete original finite Duhamel terms on a fixed actual
kept numerical bare sign path bank. Term index labels remain
even when CAR or endpoints give zero coefficients. Source
candidate; countable convergence requires original path cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Classical BigOperators
variable {F:Type}[Fintype F][DecidableEq F]
variable (A:PathMatrix F F)

def actualFirstStartupQuadKeep432:Finset (ActualOldSameBareQuadPath432 A):=by
  classical
  exact Finset.univ.biUnion (fun t:Bool×F×F=>
    Finset.univ.biUnion (fun m:F=>
      letI:Fintype (A.Path t.2.1 m):=A.finite _ _
      Finset.univ.image (fun p=>⟨t,m,p⟩)))

def actualFirstStartupAdStepKeep432:Finset (ActualOldSameBareAdStep432 A):=by
  classical
  exact ((actualFirstStartupQuadKeep432 A).product Finset.univ).image (fun p=>⟨p.1,p.2⟩)

def actualFirstStartupAdExpDegreeKeep432(d:ℕ):Finset (ActualOldSameBareAdExpPath432 A):=by
  classical
  let K:=actualFirstStartupAdStepKeep432 A
  exact (Finset.univ:Finset ((Fin (d+1)→SignedSlot F)×(Fin d→{p//p∈K}))).image
    (fun p=>⟨d,p.1,fun i=>(p.2 i).val⟩)

def actualFirstStartupAdExpKeep432(B:ℕ):Finset (ActualOldSameBareAdExpPath432 A):=
  (Finset.range (B+1)).biUnion (actualFirstStartupAdExpDegreeKeep432 A)

def actualFirstStartupDuhamelPathKeep432(B:ℕ):Finset (ActualOldSameBareDuhamelPath432 A):=by
  classical
  exact (actualFirstStartupQuadKeep432 A).biUnion (fun delta=>
    (Finset.univ:Finset (SignedSlot F×SignedSlot F)).biUnion (fun p=>
      ((actualFirstStartupAdExpKeep432 A B).product (actualFirstStartupAdExpKeep432 A B)).image
        (fun ad=>⟨delta,p.1,p.2,ad.1,ad.2⟩)))

/-- Every original ordered Duhamel factor list of length at
most orderBound. Repeated path labels are allowed at distinct
numbered positions. Empty ordered list contributes once. -/
def actualFirstStartupDuhamelTermKeep432(adBound orderBound:ℕ):
    Finset (List (ActualOldSameBareDuhamelPath432 A)):=by
  classical
  let K:=actualFirstStartupDuhamelPathKeep432 A adBound
  exact (Finset.range (orderBound+1)).biUnion (fun d=>
    (Finset.univ:Finset (Fin d→{p//p∈K})).image
      (fun f=>List.ofFn (fun j=>(f j).val)))

end Step17Source.Occupied.Marked
