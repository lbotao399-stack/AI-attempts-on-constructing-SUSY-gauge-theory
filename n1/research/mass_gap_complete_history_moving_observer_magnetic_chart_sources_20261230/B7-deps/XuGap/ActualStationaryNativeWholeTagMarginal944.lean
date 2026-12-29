import XuGap.ActualStationaryTwoStageTagMarginal944
import XuGap.OriginalNativeWholePredictorRoster944

/-! The literal original §7.1 full raw reference tag law, with its true
shared site-frame tuple and conditional bond and tree probabilities.
A retained reading that ignores the tree and omitted tags may be
marginalized only after every retained bond dependency lies in the
retained site roster. The original signed marked gas is not removed. -/
noncomputable section
namespace XuGap.ActualStationaryNativeWholeTagMarginal944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config)
open XuGap.ActualStationaryTwoStageTagMarginal944
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]

theorem nativeWholeTag_retained_marginal
    (p:Site m→Prop) (r:Link m→Prop) [DecidablePred p] [DecidablePred r]
    (s:Config n→Site m→A→ℝ)
    (b:Config n→(Site m→A)→Link m→B→ℝ)
    (t:Config n→(Site m→A)→(Link m→B)→T→ℝ)
    (U:Config n)
    (bLocal:({y:Site m//p y}→A)→{e:Link m//r e}→B→ℝ)
    (hs:∀ y,∑ a,s U y a=1) (hb:∀ i e,∑ j,b U i e j=1)
    (ht:∀ i j,∑ k,t U i j k=1)
    (hLocal:∀ i (e:{e:Link m//r e}) j,b U i e j=bLocal (fun y=>i y) e j)
    (f:({y:Site m//p y}→A)→({e:Link m//r e}→B)→ℂ):
    (∑ R:OriginalWholeTag944 m A B T,
      f (fun y=>R.1 y) (fun e=>R.2.1 e)*(originalWholeWeight944 s b t U R:ℂ))=
    ∑ i:({y:Site m//p y}→A),∑ j:({e:Link m//r e}→B),
      f i j*(∏ y:{y:Site m//p y},(s U y (i y):ℂ))*(∏ e:{e:Link m//r e},(bLocal i e (j e):ℂ)):=by
  classical
  have h₁:∀ y:Site m,∑ a:A,(s U y a:ℂ)=1:=by
    intro y;rw [←Complex.ofReal_sum,hs,Complex.ofReal_one]
  have h₂:∀ i (e:Link m),∑ j:B,(b U i e j:ℂ)=1:=by
    intro i e;rw [←Complex.ofReal_sum,hb,Complex.ofReal_one]
  have h₃:∀ i j,∑ k:T,(t U i j k:ℂ)=1:=by
    intro i j;rw [←Complex.ofReal_sum,ht,Complex.ofReal_one]
  calc
    _=(∑ i:Site m→A,∑ j:Link m→B,
      f (fun y=>i y) (fun e=>j e)*(∏ y,(s U y (i y):ℂ))*(∏ e,(b U i e (j e):ℂ))):=by
      simp only [OriginalWholeTag944,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [originalWholeWeight944,Prod.fst,Prod.snd,Complex.ofReal_mul,Complex.ofReal_prod,←mul_assoc]
      rw [←Finset.mul_sum,h₃,mul_one]
    _=_:=two_stage_raw_tag_marginal p r (fun y a=>(s U y a:ℂ))
      (fun i e j=>(b U i e j:ℂ)) (fun i e j=>(bLocal i e j:ℂ)) h₁ h₂
        (fun i e j=>congrArg Complex.ofReal (hLocal i e j)) f

end XuGap.ActualStationaryNativeWholeTagMarginal944
end
#print axioms XuGap.ActualStationaryNativeWholeTagMarginal944.nativeWholeTag_retained_marginal

