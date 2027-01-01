import ActualPortHeatSubsetTopDegree432
/-! The selected fully occupied pair subset is exactly the native
filled P J vector, not merely a unit scalar multiple.  Both top
orientation and the empty subset are paid by native pairWave and
the exact rank selector. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatSubsetTopFilled432(P J:Op n)(l:List (ℂ×Op n))
    (hP:IsStarProjection P)(htrace:P.trace=(2*l.length:ℕ))
    (hcap:2*l.length≤Fintype.card n)
    (hOne:∀e∈l,e.1=1)(hA:∀e∈l,actualPortGrassForm432 e.2^2=0)
    (hPsum:P*J*Pᵀ=(l.map fun e=>e.1 • e.2).sum):
    filled P J=actualPortCreationVac432 (actualPortHeatAllPairProduct432 l):=by
  unfold filled
  rw [actualPortLineIsGradeQuant432 P hP (2*l.length) htrace hcap,act_mul,pair_cov,hPsum,
    actualPortHeatWeightedKetRosterFock432 l hA,map_list_sum,List.map_map]
  have hterm:∀e∈actualPortHeatKetSubset432 l,
      acts (selector n (2*l.length)) (e.1 • actualPortCreationVac432 e.2.2.2)=
        actualPortCreationVac432 (if e.2.1=l.length then e.1 • e.2.2.2 else 0):=by
    intro e he
    have hd:=(actualPortHeatKetSubsetDegree432 l e he).2
    rw [map_smul,actualPortSelectorOnDegree432 (2*e.2.1) (2*l.length) _ hd]
    by_cases h:e.2.1=l.length
    · simp [h]
    · have hn:2*e.2.1≠2*l.length:=by omega
      simp [h,hn]
  have hm:((actualPortHeatKetSubset432 l).map (fun e=>
      acts (selector n (2*l.length)) (e.1 • actualPortCreationVac432 e.2.2.2)))=
      ((actualPortHeatKetSubset432 l).map fun e=>
        actualPortCreationVac432 (if e.2.1=l.length then e.1 • e.2.2.2 else 0)):=by
    apply List.map_congr_left
    exact hterm
  change ((actualPortHeatKetSubset432 l).map (fun e=>
      acts (selector n (2*l.length)) (e.1 • actualPortCreationVac432 e.2.2.2))).sum=_
  rw [hm]
  change ((actualPortHeatKetSubset432 l).map ((actualPortCreationVac432 : actualPortGrass432 n→Wave n) ∘
    (fun e=>if e.2.1=l.length then e.1 • e.2.2.2 else 0))).sum=_
  rw [←List.map_map,←map_list_sum,actualPortHeatKetSubsetTop432]
  have hw:(l.map Prod.fst).prod=1:=by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    exact hOne e he
  rw [hw,one_smul]
end
end Paper
#print axioms Paper.actualPortHeatSubsetTopFilled432
