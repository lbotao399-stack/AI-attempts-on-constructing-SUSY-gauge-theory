import XuGap.ActualStationaryNativeWholeTagMarginal944
import XuGap.ActualStationaryTagRestriction944

/-! True original retained raw tag law from complete finite site-query
dependence of every retained conditional bond factor. No independently
provided local likelihood: its value is the original factor evaluated
on one fixed completion, proved independent of omitted inputs. -/
noncomputable section
namespace XuGap.ActualStationaryNativeLocalTagLaw944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config)
open XuGap.ActualStationaryNativeWholeTagMarginal944
open XuGap.ActualStationaryTagRestriction944
open XuGap.ActualStationaryBranchQueries948
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]

theorem nativeWholeTag_local_query_marginal
    (p:Site m→Prop) (r:Link m→Prop) [DecidablePred p] [DecidablePred r]
    (s:Config n→Site m→A→ℝ)
    (b:Config n→(Site m→A)→Link m→B→ℝ)
    (t:Config n→(Site m→A)→(Link m→B)→T→ℝ)
    (U:Config n) (a₀:A)
    (Rq:{e:Link m//r e}→B→Finset (Site m))
    (hRq:∀ e j y,y∈Rq e j→p y)
    (hRead:∀ e j,Reads (Rq e j) (fun i=>b U i e j))
    (hs:∀ y,∑ a,s U y a=1) (hb:∀ i e,∑ j,b U i e j=1)
    (ht:∀ i j,∑ k,t U i j k=1)
    (f:({y:Site m//p y}→A)→({e:Link m//r e}→B)→ℂ):
    (∑ R:OriginalWholeTag944 m A B T,
      f (fun y=>R.1 y) (fun e=>R.2.1 e)*(originalWholeWeight944 s b t U R:ℂ))=
    ∑ i:({y:Site m//p y}→A),∑ j:({e:Link m//r e}→B),
      f i j*(∏ y:{y:Site m//p y},(s U y (i y):ℂ))*
        (∏ e:{e:Link m//r e},(restrictRead p a₀ (fun I=>b U I e (j e)) i:ℂ)):=by
  let bLocal:=fun (i:{y:Site m//p y}→A) (e:{e:Link m//r e}) (j:B)=>
    restrictRead p a₀ (fun I=>b U I e j) i
  have hLocal:∀ i (e:{e:Link m//r e}) j,b U i e j=bLocal (fun y=>i y) e j:=by
    intro i e j
    exact restrictRead_from_queries p a₀ (Rq e j) (fun I=>b U I e j) (hRq e j) (hRead e j) i
  exact nativeWholeTag_retained_marginal p r s b t U bLocal hs hb ht hLocal f

end XuGap.ActualStationaryNativeLocalTagLaw944
end
#print axioms XuGap.ActualStationaryNativeLocalTagLaw944.nativeWholeTag_local_query_marginal

