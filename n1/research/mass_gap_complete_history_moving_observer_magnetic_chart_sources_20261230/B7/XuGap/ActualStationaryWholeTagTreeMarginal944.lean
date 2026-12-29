import XuGap.ActualStationaryNativeWholeTagMarginal944

/-! Actual November §7.1 and §11.1: independent internal tree data at
each coarse physical site with its original finite normalized law.
Keep the actual retained tree subset in every observer instead of
discarding the whole tree as in the older raw cylinder. Eliminate
only unused tree tags, then unused bond/site tags after true query
closure. No uniform tree law or signed interacting independence. -/
noncomputable section
namespace XuGap.ActualStationaryWholeTagTreeMarginal944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config)
open XuGap.ActualStationaryFiniteTagSubset944
open XuGap.ActualStationaryTwoStageTagMarginal944
variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]

theorem nativeWholeTag_retained_tree_marginal
    (p:Site m→Prop) (r:Link m→Prop) (q:Site m→Prop)
    [DecidablePred p][DecidablePred r][DecidablePred q]
    (s:Config n→Site m→A→ℝ)
    (b:Config n→(Site m→A)→Link m→B→ℝ)
    (t:Site m→T→ℝ)(U:Config n)
    (bLocal:({y:Site m//p y}→A)→{e:Link m//r e}→B→ℝ)
    (hs:∀ y,∑ a,s U y a=1)(hb:∀ i e,∑ j,b U i e j=1)
    (ht:∀ y,∑ k,t y k=1)
    (hLocal:∀ i (e:{e:Link m//r e}) j,b U i e j=bLocal (fun y=>i y) e j)
    (f:({y:Site m//p y}→A)→({e:Link m//r e}→B)→({y:Site m//q y}→T)→ℂ):
    (∑ R:OriginalWholeTag944 m A B (Site m→T),
      f (fun y=>R.1 y) (fun e=>R.2.1 e) (fun y=>R.2.2 y)*
        (originalWholeWeight944 s b (fun _ _ _ k=>∏ y,t y (k y)) U R:ℂ))=
    ∑ i:({y:Site m//p y}→A),∑ j:({e:Link m//r e}→B),∑ k:({y:Site m//q y}→T),
      f i j k*(∏ y:{y:Site m//p y},(s U y (i y):ℂ))*
        (∏ e:{e:Link m//r e},(bLocal i e (j e):ℂ))*
        (∏ y:{y:Site m//q y},(t y (k y):ℂ)):=by
  classical
  have h₁:∀ y:Site m,∑ a:A,(s U y a:ℂ)=1:=by
    intro y;rw [←Complex.ofReal_sum,hs,Complex.ofReal_one]
  have h₂:∀ i (e:Link m),∑ j:B,(b U i e j:ℂ)=1:=by
    intro i e;rw [←Complex.ofReal_sum,hb,Complex.ofReal_one]
  have h₃:∀ y:Site m,∑ k:T,(t y k:ℂ)=1:=by
    intro y;rw [←Complex.ofReal_sum,ht,Complex.ofReal_one]
  let F:({y:Site m//p y}→A)→({e:Link m//r e}→B)→ℂ:=
    fun i j=>∑ k:({y:Site m//q y}→T),f i j k*(∏ y:{y:Site m//q y},(t y (k y):ℂ))
  calc
    _=(∑ i:Site m→A,∑ j:Link m→B,
      F (fun y=>i y) (fun e=>j e)*(∏ y,(s U y (i y):ℂ))*(∏ e,(b U i e (j e):ℂ))):=by
      simp only [OriginalWholeTag944,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [originalWholeWeight944,Prod.fst,Prod.snd,Complex.ofReal_mul,Complex.ofReal_prod,←mul_assoc]
      rw [finite_tag_subset_marginal q (fun y k=>(t y k:ℂ)) h₃
        (fun k=>f (fun y=>i y) (fun e=>j e) k*(∏ y,(s U y (i y):ℂ))*(∏ e,(b U i e (j e):ℂ)))]
      unfold F
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=(∑ i:({y:Site m//p y}→A),∑ j:({e:Link m//r e}→B),
      F i j*(∏ y:{y:Site m//p y},(s U y (i y):ℂ))*(∏ e:{e:Link m//r e},(bLocal i e (j e):ℂ))):=
      two_stage_raw_tag_marginal p r (fun y a=>(s U y a:ℂ))
        (fun i e j=>(b U i e j:ℂ)) (fun i e j=>(bLocal i e j:ℂ))
        h₁ h₂ (fun i e j=>congrArg Complex.ofReal (hLocal i e j)) F
    _=_:=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

end XuGap.ActualStationaryWholeTagTreeMarginal944
end
#print axioms XuGap.ActualStationaryWholeTagTreeMarginal944.nativeWholeTag_retained_tree_marginal
