import Mathlib.Analysis.Complex.Exponential
namespace Step17Source.Occupied.Marked
noncomputable section
variable {G I:Type}
inductive RatioLabel (G I : Type*) where
  | linear (i:I)
  | quadratic (i j:I) (first:G) (rest:List G)
def ratioEndpoints : RatioLabel G I → List I
  | .linear i=>[i]
  | .quadratic i j _ _=>[i,j]
def ratioFullReads (loc : I↪G) : RatioLabel G I → List G
  | .linear i=>[loc i]
  | .quadratic i j x l=>loc i::x::l++[loc j]

variable [DecidableEq I](U:Finset I)
def actualOldRatioRestrictLabel432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):RatioLabel G U:=
  match q with
  | .linear i=>.linear ⟨i,hq i (by simp [ratioEndpoints])⟩
  | .quadratic i j x l=>
    .quadratic ⟨i,hq i (by simp [ratioEndpoints])⟩
      ⟨j,hq j (by simp [ratioEndpoints])⟩ x l

def actualOldRatioForgetLabel432(q:RatioLabel G U):RatioLabel G I:=
  match q with
  | .linear i=>.linear i.val
  | .quadratic i j x l=>.quadratic i.val j.val x l

theorem actualOldRatioRestrictForget432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):
    actualOldRatioForgetLabel432 U (actualOldRatioRestrictLabel432 U q hq)=q:=by
  cases q <;> rfl

theorem actualOldRatioRestrictEndpoints432(q:RatioLabel G I)
    (hq:∀i∈ratioEndpoints q,i∈U):
    (ratioEndpoints (actualOldRatioRestrictLabel432 U q hq)).map Subtype.val=
      ratioEndpoints q:=by cases q <;> rfl

def actualOldNativeFixedCoefficientRatioMayer432 (a:ℂ)(q:RatioLabel G I)(z:I→ℝ):ℂ:=
  Complex.exp (a*((ratioEndpoints q).map fun i=>(z i:ℂ)).prod)-1

theorem actualOldNativeFixedCoefficientRatioMayerReadEq432
    (a:ℂ)(q:RatioLabel G I)(z z':I→ℝ)
    (h:∀i∈ratioEndpoints q,z i=z' i):
    actualOldNativeFixedCoefficientRatioMayer432 a q z=
      actualOldNativeFixedCoefficientRatioMayer432 a q z':=by
  unfold actualOldNativeFixedCoefficientRatioMayer432
  have hmap:((ratioEndpoints q).map fun i=>(z i:ℂ))=
      ((ratioEndpoints q).map fun i=>(z' i:ℂ)):=by
    apply List.map_congr_left
    intro i hi
    rw [h i hi]
  rw [hmap]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRatioRestrictForget432
#print axioms Step17Source.Occupied.Marked.actualOldRatioRestrictEndpoints432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedCoefficientRatioMayerReadEq432
