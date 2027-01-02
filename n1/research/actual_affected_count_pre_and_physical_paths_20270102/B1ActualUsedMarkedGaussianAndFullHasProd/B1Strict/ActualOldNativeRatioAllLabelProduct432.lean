import ActualOldNativeRatioAllLabelAbsolute432
import ActualOldNativeRatioFullOrderedExponent432
/-! Unconditional finite-stage (fixed z) product over the true full
countable label type, independent of degree grouping. Absolute
summability of every exponent was proved from same E row cap. No
uniform Gaussian or connected-activity estimate asserted. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851 XuGap.ActualRowColQuadratic851 Filter
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {G I:Type}[Fintype G][DecidableEq G][Nonempty G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioAllLabelTsum432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(active:Finset G)(e:I≃active)(z:I→ℝ):
    let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    (∑'l:RatioLabel G I,ratioExponent A O j β g loc z l)=
      -β*(g:ℂ)*((zz⬝ᵥ(A*ᵥactualFullMean A O j+j):ℝ):ℂ)+
      β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance A O)⁻¹-A)*ᵥzz):ℝ):ℂ):=by
  intro loc zz
  let f:=ratioExponent A O j β g loc z
  have hn:=actualOldNativeRatioAllLabelAbsolute432 A O δ B hδ hδ1 hB hE hA j β g loc z
  have hs:Summable f:=Summable.of_norm_bounded hn (fun _=>le_rfl)
  let e0:=actualOldNativeRatioAllLabelEquiv432 (G:=G) (I:=I)
  have he0:Summable (f∘actualOldNativeRatioAllLabelDecode432):=e0.summable_iff.mpr hs
  have hl:=he0.comp_injective Sum.inl_injective
  have hq:=he0.comp_injective Sum.inr_injective
  have h0:(∑'l:RatioLabel G I,f l)=
      (∑i:I,f (.linear i))+(∑'n:ℕ,∑i:I,∑k:I,∑x:G,∑p:Fin n→G,f (.quadratic i k x (List.ofFn p))):=by
    rw [←e0.tsum_eq f]
    change (∑'l:I⊕(Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n),f (actualOldNativeRatioAllLabelDecode432 l))=_
    let F:=fun l:I⊕(Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n)=>f (actualOldNativeRatioAllLabelDecode432 l)
    have hL:Summable (F∘Sum.inl):=hl
    have hQ:Summable (F∘Sum.inr):=hq
    change (∑'l,F l)=_
    rw [Summable.tsum_sum hL hQ]
    change (∑'i:I,f (.linear i))+(∑'r:Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n,
       f (actualOldNativeQuadraticRatioDecoder432 r.1 r.2))=_
    have hQ':Summable (fun r:Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n=>f (actualOldNativeQuadraticRatioDecoder432 r.1 r.2)):=hQ
    rw [hQ'.tsum_sigma]
    simp only [tsum_fintype,Fintype.sum_prod_type,actualOldNativeQuadraticRatioDecoder432]
  have hp(i k:I):Summable (fun n:ℕ=>∑x:G,∑p:Fin n→G,f (.quadratic i k x (List.ofFn p))):=
    (actualOldNativeRatioOrderedQuadraticTsum432 A O hC δ B hδ hδ1 hB hE hA j β g loc z i k).1
  have h1(i:I):Summable (fun n:ℕ=>∑k:I,∑x:G,∑p:Fin n→G,f (.quadratic i k x (List.ofFn p))):=by
    classical
    have hx(s:Finset I):Summable (fun n:ℕ=>∑k∈s,∑x:G,∑p:Fin n→G,f (.quadratic i k x (List.ofFn p))):=by
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert k s hk ih=>
        simp_rw [Finset.sum_insert hk]
        exact (hp i k).add ih
    exact hx Finset.univ
  rw [h0,Summable.tsum_finsetSum (fun i _=>h1 i)]
  simp_rw [Summable.tsum_finsetSum (fun k _=>hp _ k)]
  exact actualOldNativeRatioFullOrderedExponent432 A O hC δ B hδ hδ1 hB hE hA j β g active e z

theorem actualOldNativeRatioAllLabelProduct432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(active:Finset G)(e:I≃active)(z:I→ℝ):
    let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    HasProd (fun l:RatioLabel G I=>1+(Complex.exp (ratioExponent A O j β g loc z l)-1))
      (Complex.exp (-β*(g:ℂ)*((zz⬝ᵥ(A*ᵥactualFullMean A O j+j):ℝ):ℂ)+
        β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance A O)⁻¹-A)*ᵥzz):ℝ):ℂ))):=by
  intro loc zz
  let f:=ratioExponent A O j β g loc z
  have hn:=actualOldNativeRatioAllLabelAbsolute432 A O δ B hδ hδ1 hB hE hA j β g loc z
  have hs:Summable f:=Summable.of_norm_bounded hn (fun _=>le_rfl)
  have ht:=actualOldNativeRatioAllLabelTsum432 A O hC δ B hδ hδ1 hB hE hA j β g active e z
  have hlim:=Complex.continuous_exp.continuousAt.tendsto.comp hs.hasSum
  change (∑'l:RatioLabel G I,f l)=_ at ht
  rw [←ht]
  apply hlim.congr
  intro s
  change Complex.exp (∑l∈s,f l)=∏l∈s,(1+(Complex.exp (f l)-1))
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro l _
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioAllLabelTsum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioAllLabelProduct432
