import Mathlib

/-! Ordered signed product comparison, original actual path/CAR
occurrences. The distinguished difference recursion preserves
noncommuting order and no empty delta monomial. -/
namespace XuGap
noncomputable section
variable {R:Type*} [Ring R]

def originalOrderedBase944 (l:List (R×R)):R:=(l.map Prod.fst).prod
def originalOrderedFull944 (l:List (R×R)):R:=(l.map (fun x=>x.1+x.2)).prod

def originalOrderedDelta944 : List (R×R)→R
  | []=>0
  | h::t=>h.1*originalOrderedDelta944 t+h.2*originalOrderedFull944 t

theorem originalOrderedDeltaExact944 (l:List (R×R)):
    originalOrderedFull944 l-originalOrderedBase944 l=originalOrderedDelta944 l:=by
  induction l with
  | nil=>simp [originalOrderedFull944,originalOrderedBase944,originalOrderedDelta944]
  | cons h t ih=>
    simp only [originalOrderedFull944,originalOrderedBase944,List.map_cons,List.prod_cons] at ih ⊢
    unfold originalOrderedDelta944
    rw [←ih]
    unfold originalOrderedFull944
    noncomm_ring

#print axioms originalOrderedDeltaExact944
end
end XuGap
