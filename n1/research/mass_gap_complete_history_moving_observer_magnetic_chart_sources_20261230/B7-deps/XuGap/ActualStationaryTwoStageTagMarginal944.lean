import XuGap.ActualStationaryFiniteTagSubset944

/-! Ordered raw two-stage physical tag marginal. First eliminate unused
conditional bond tags given the entire earlier shared frame tuple.
Then remove only unused site tags after every retained conditional
factor and observable has been registered on the retained site roster.
No product of independent site-frame samples is introduced inside a
retained bond; all dependent endpoints use one shared tuple. -/
noncomputable section
namespace XuGap.ActualStationaryTwoStageTagMarginal944
open scoped BigOperators
open XuGap.ActualStationaryFiniteTagSubset944
variable {Y E A B:Type*} [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype A] [Fintype B]

theorem two_stage_raw_tag_marginal
    (p:Y→Prop) (r:E→Prop) [DecidablePred p] [DecidablePred r]
    (s:Y→A→ℂ) (b:(Y→A)→E→B→ℂ)
    (bLocal:({y:Y//p y}→A)→{e:E//r e}→B→ℂ)
    (hs:∀ y,∑ a,s y a=1) (hb:∀ i e,∑ j,b i e j=1)
    (hLocal:∀ i (e:{e:E//r e}) j,b i e j=bLocal (fun y=>i y) e j)
    (f:({y:Y//p y}→A)→({e:E//r e}→B)→ℂ):
    (∑ i:Y→A,∑ j:E→B,
      f (fun y=>i y) (fun e=>j e)*(∏ y,s y (i y))*(∏ e,b i e (j e)))=
    ∑ i:({y:Y//p y}→A),∑ j:({e:E//r e}→B),
      f i j*(∏ y:{y:Y//p y},s y (i y))*(∏ e:{e:E//r e},bLocal i e (j e)):=by
  classical
  let F:({y:Y//p y}→A)→ℂ:=fun i=>∑ j:({e:E//r e}→B),f i j*(∏ e:{e:E//r e},bLocal i e (j e))
  calc
    _=(∑ i:Y→A,F (fun y=>i y)*(∏ y,s y (i y))):=by
      apply Finset.sum_congr rfl
      intro i _
      have h:=finite_tag_subset_marginal r (b i) (hb i)
        (fun j=>f (fun y=>i y) j*(∏ y,s y (i y)))
      rw [h]
      unfold F
      simp_rw [hLocal]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=(∑ i:({y:Y//p y}→A),F i*(∏ y:{y:Y//p y},s y (i y))):=
      finite_tag_subset_marginal p s hs F
    _=_:=by
      apply Finset.sum_congr rfl
      intro i _
      unfold F
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

end XuGap.ActualStationaryTwoStageTagMarginal944
end
#print axioms XuGap.ActualStationaryTwoStageTagMarginal944.two_stage_raw_tag_marginal

