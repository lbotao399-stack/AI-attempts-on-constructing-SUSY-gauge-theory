import ActualPortHeatWeightedKetSubset432
/-! Every actual subset ket has its literal homogeneous pair degree;
only the unique fully occupied roster reaches the full pair count.
This is needed to identify the subset coefficient with the actual
filled projector, rather than merely its determinant-line span. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortCreationVacMulForm432(A:Op n)(O:actualPortGrass432 n):
    actualPortCreationVac432 (actualPortGrassForm432 A*O)=
      acts (coupl A) (actualPortCreationVac432 O):=by
  change acts (actualPortCreationAlg432 (actualPortGrassForm432 A*O)) (vacuum n)=
    acts (coupl A) (acts (actualPortCreationAlg432 O) (vacuum n))
  rw [map_mul,actualPortCreationForm432,act_mul]
theorem actualPortHeatKetSubsetDegree432(l:List (ℂ×Op n)):
    ∀e∈actualPortHeatKetSubset432 l,
      e.2.1≤l.length ∧ Degree (2*e.2.1) (actualPortCreationVac432 e.2.2.2):=by
  induction l with
  | nil=>
    intro e he
    simp only [actualPortHeatKetSubset432,List.mem_singleton] at he
    subst e
    refine ⟨by simp,?_⟩
    change Degree 0 (acts (actualPortCreationAlg432 1) (vacuum n))
    rw [map_one,act_one]
    exact basis_degree ∅
  | cons p l ih=>
    intro e he
    simp only [actualPortHeatKetSubset432,List.mem_append,List.mem_map] at he
    rcases he with h|⟨q,hq,rfl⟩
    · exact ⟨by have hr:=(ih e h).1;simp;omega,(ih e h).2⟩
    · obtain ⟨hql,hqd⟩:=ih q hq
      refine ⟨by simp;omega,?_⟩
      change Degree (2*(q.2.1+1)) (actualPortCreationVac432 (actualPortGrassForm432 p.2*q.2.2.2))
      rw [actualPortCreationVacMulForm432, show 2*(q.2.1+1)=2*q.2.1+2 by omega]
      exact hqd.couplD p.2

def actualPortHeatAllPairProduct432(l:List (ℂ×Op n)):actualPortGrass432 n:=
  (l.map fun e=>actualPortGrassForm432 e.2).prod
theorem actualPortHeatKetSubsetTop432(l:List (ℂ×Op n)):
    ((actualPortHeatKetSubset432 l).map fun e=>if e.2.1=l.length then e.1 • e.2.2.2 else 0).sum=
      (l.map Prod.fst).prod • actualPortHeatAllPairProduct432 l:=by
  induction l with
  | nil=>simp [actualPortHeatKetSubset432,actualPortHeatAllPairProduct432]
  | cons p l ih=>
    simp only [actualPortHeatKetSubset432,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.length_cons]
    have hz:((actualPortHeatKetSubset432 l).map fun e=>
        if e.2.1=l.length+1 then e.1 • e.2.2.2 else 0).sum=0:=by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
      have hn:e.2.1≠l.length+1:=by have h:=(actualPortHeatKetSubsetDegree432 l e he).1;omega
      simp [hn]
    rw [hz,zero_add]
    have hterm:∀q:ActualPortHeatKetTerm432 n,
        (if q.2.1+1=l.length+1 then (p.1*q.1) •
          (actualPortGrassForm432 p.2*q.2.2.2) else 0)=
          (p.1 • actualPortGrassForm432 p.2)*
            (if q.2.1=l.length then q.1 • q.2.2.2 else 0):=by
      intro q
      by_cases h:q.2.1=l.length
      · simp [h,smul_smul,mul_comm]
      · simp [h]
    simp_rw [hterm]
    let L:=actualPortHeatKetSubset432 l
    have hsum:((L.map fun e=>(p.1 • actualPortGrassForm432 p.2)*
        (if e.2.1=l.length then e.1 • e.2.2.2 else 0))).sum=
        (p.1 • actualPortGrassForm432 p.2)*
          ((L.map fun e=>if e.2.1=l.length then e.1 • e.2.2.2 else 0)).sum:=by
      exact actualPortListMulMapSum432 (p.1 • actualPortGrassForm432 p.2)
        (fun e=>if e.2.1=l.length then e.1 • e.2.2.2 else 0) L
    rw [hsum,ih]
    simp [actualPortHeatAllPairProduct432,smul_smul,mul_comm]
end
end Paper
#print axioms Paper.actualPortHeatKetSubsetDegree432
#print axioms Paper.actualPortHeatKetSubsetTop432
