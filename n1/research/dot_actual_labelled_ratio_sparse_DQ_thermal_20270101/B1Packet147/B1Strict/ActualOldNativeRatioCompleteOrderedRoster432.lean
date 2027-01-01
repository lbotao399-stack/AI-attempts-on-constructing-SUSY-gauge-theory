import ActualOldNativeRatioOccurrenceCore432
import Mathlib.Data.List.OfFn
/-! Exact finite-depth roster of all original quadratic ratio labels.
Repeated intermediate coordinates and both endpoints retained.
No Finset deduplication of the ordered list inside a label. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {G I:Type}
abbrev ActualOldNativeQuadraticRatioRoster432 (G I:Type)(k:ℕ):=
  I×I×G×(Fin k→G)
def actualOldNativeQuadraticRatioDecoder432(k:ℕ)
    (r:ActualOldNativeQuadraticRatioRoster432 G I k):RatioLabel G I:=
  .quadratic r.1 r.2.1 r.2.2.1 (List.ofFn r.2.2.2)
theorem actualOldNativeQuadraticRatioDecoderInjective432(k:ℕ):
    Function.Injective (actualOldNativeQuadraticRatioDecoder432 (G:=G) (I:=I) k):=by
  rintro ⟨i,j,x,a⟩ ⟨i',j',x',b⟩ h
  have h1:i=i'∧j=j'∧x=x'∧List.ofFn a=List.ofFn b:=by
    simpa only [actualOldNativeQuadraticRatioDecoder432,RatioLabel.quadratic.injEq] using h
  obtain ⟨rfl,rfl,rfl,hab⟩:=h1
  rw [List.ofFn_inj.mp hab]
theorem actualOldNativeQuadraticRatioDecoderComplete432(k:ℕ)(i j:I)(x:G)(l:List G)(hl:l.length=k):
    ∃r:ActualOldNativeQuadraticRatioRoster432 G I k,
      actualOldNativeQuadraticRatioDecoder432 k r=.quadratic i j x l:=by
  subst k
  exact ⟨(i,j,x,l.get),by simp [actualOldNativeQuadraticRatioDecoder432,List.ofFn_get]⟩
theorem actualOldNativeQuadraticRatioDecoderReads432(k:ℕ)(loc:I↪G)
    (r:ActualOldNativeQuadraticRatioRoster432 G I k):
    ratioFullReads loc (actualOldNativeQuadraticRatioDecoder432 k r)=
      loc r.1::r.2.2.1::List.ofFn r.2.2.2++[loc r.2.1]∧
    ratioEndpoints (actualOldNativeQuadraticRatioDecoder432 k r)=[r.1,r.2.1]:=by
  exact ⟨rfl,rfl⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeQuadraticRatioDecoderInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeQuadraticRatioDecoderComplete432
#print axioms Step17Source.Occupied.Marked.actualOldNativeQuadraticRatioDecoderReads432
