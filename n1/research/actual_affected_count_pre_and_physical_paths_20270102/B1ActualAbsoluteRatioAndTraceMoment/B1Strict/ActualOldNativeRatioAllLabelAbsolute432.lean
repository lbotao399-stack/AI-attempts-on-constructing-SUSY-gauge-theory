import ActualOldNativeRatioCompleteOrderedRoster432
import ActualOldNativeRatioOrderedAbsoluteDegree432
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! Exact whole COUNTABLE original ratio label roster. Absolute
summability here is at one fixed held z, not a uniform Gaussian/L^p
or component estimate. True list length and repeated occurrences
remain part of the label; every original linear and quadratic once. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}
def actualOldNativeRatioAllLabelDecode432 : (I⊕(Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n))→RatioLabel G I
  | .inl i=>.linear i
  | .inr ⟨n,r⟩=>actualOldNativeQuadraticRatioDecoder432 n r

theorem actualOldNativeRatioAllLabelDecodeBijective432:
    Function.Bijective (actualOldNativeRatioAllLabelDecode432 (G:=G) (I:=I)):=by
  constructor
  · intro a b h
    cases a with
    | inl i=>
      cases b with
      | inl k=>simpa [actualOldNativeRatioAllLabelDecode432] using h
      | inr r=>obtain ⟨n,r⟩:=r; obtain ⟨k,l,x,p⟩:=r; simp [actualOldNativeRatioAllLabelDecode432,actualOldNativeQuadraticRatioDecoder432] at h
    | inr r=>
      cases b with
      | inl k=>obtain ⟨n,r⟩:=r; obtain ⟨i,j,x,p⟩:=r; simp [actualOldNativeRatioAllLabelDecode432,actualOldNativeQuadraticRatioDecoder432] at h
      | inr s=>
        obtain ⟨n,r⟩:=r
        obtain ⟨m,s⟩:=s
        have hnm:n=m:=by
          obtain ⟨i,j,x,p⟩:=r
          obtain ⟨k,l,y,q⟩:=s
          have hh:List.ofFn p=List.ofFn q:=(by simpa [actualOldNativeRatioAllLabelDecode432,actualOldNativeQuadraticRatioDecoder432] using h : i=k∧j=l∧x=y∧List.ofFn p=List.ofFn q).2.2.2
          simpa using congrArg List.length hh
        subst m
        have hr:r=s:=actualOldNativeQuadraticRatioDecoderInjective432 n h
        subst s
        rfl
  · intro l
    cases l with
    | linear i=>exact ⟨.inl i,rfl⟩
    | quadratic i k x p=>
      obtain ⟨r,hr⟩:=actualOldNativeQuadraticRatioDecoderComplete432 p.length i k x p rfl
      exact ⟨.inr ⟨p.length,r⟩,hr⟩

def actualOldNativeRatioAllLabelEquiv432:(I⊕(Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n))≃RatioLabel G I:=
  Equiv.ofBijective actualOldNativeRatioAllLabelDecode432 actualOldNativeRatioAllLabelDecodeBijective432

variable [Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioAllLabelAbsolute432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)(hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ):
    Summable (fun l:RatioLabel G I=>‖ratioExponent A O j β g loc z l‖):=by
  classical
  let f:=fun l:RatioLabel G I=>‖ratioExponent A O j β g loc z l‖
  let e:=actualOldNativeRatioAllLabelEquiv432 (G:=G) (I:=I)
  apply e.summable_iff.mp
  change Summable (f∘actualOldNativeRatioAllLabelDecode432)
  apply Summable.sum
  · exact Summable.of_finite
  · apply (summable_sigma_of_nonneg (fun x=>norm_nonneg _)).2
    refine ⟨fun n=>Summable.of_finite,?_⟩
    simp only [tsum_fintype,Fintype.sum_prod_type,Function.comp_apply,actualOldNativeRatioAllLabelDecode432,
      actualOldNativeQuadraticRatioDecoder432,f]
    have hfin(s:Finset I)(h:I→ℕ→ℝ)(hh:∀i∈s,Summable (h i)):
        Summable (fun n=>∑i∈s,h i n):=by
      classical
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert i s hi ih=>
        simp_rw [Finset.sum_insert hi]
        exact (hh i (Finset.mem_insert_self _ _)).add (ih (fun k hk=>hh k (Finset.mem_insert_of_mem hk)))
    apply hfin Finset.univ
    intro i _
    apply hfin Finset.univ
    intro k _
    exact actualOldNativeRatioOrderedAbsoluteSummable432 A O δ B hδ hδ1 hB hE hA j β g loc z i k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioAllLabelDecodeBijective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioAllLabelAbsolute432
