import XuGap.ActualStationaryCurvatureExpandBound948

/-! Same countable root history, explicitly expanded over each actual
finite curvature roster. Sigma index keeps every original label and
every ordered alternative, including duplicate plaquette slots. -/
noncomputable section
namespace XuGap.ActualStationaryCountableCurvature948
open scoped BigOperators
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCurvatureExpand948 XuGap.ActualStationaryCurvatureExpandBound948
variable {M N L:Type*}

def expandedIndex (R:M→List (ℂ×N)) (p:L→List M) := Σ l:L, Fin (expand R (p l)).length

def expandedValue (R:M→List (ℂ×N)) (p:L→List M) (z:L→ℂ) (v:N→ℂ)
    (t:expandedIndex R p):ℂ :=
  let q := (expand R (p t.1)).get t.2
  eval v (z t.1*q.1) q.2

theorem finite_read (R:M→List (ℂ×N)) (p:List M) (z:ℂ) (v:N→ℂ) :
    (∑ i:Fin (expand R p).length,eval v (z*((expand R p).get i).1) ((expand R p).get i).2)=
      eval (replacement R v) z p := by
  let q:=expand R p
  let g:ℂ×List N→ℂ := fun t=>z*eval v t.1 t.2
  have he : ∑ i:Fin q.length,g (q.get i) = (q.map g).sum := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map q g)
  calc
    _=∑ i:Fin q.length,g (q.get i):=by apply Finset.sum_congr rfl; intro i _; simp [g,eval,mul_assoc,q]
    _=(q.map g).sum:=he
    _=z*((q.map (fun t=>eval v t.1 t.2)).sum):=by rw [←list_sum_mul,List.map_map]; rfl
    _=_:=by rw [show q=expand R p from rfl,expand_read]; simp [eval]

theorem countable_read (R:M→List (ℂ×N)) (p:L→List M) (z:L→ℂ) (v:N→ℂ)
    (B:ℝ) (hB:0≤B) (hBv:∀ n,‖v n‖≤B)
    (hc:∀ m t,t∈R m→‖t.1‖≤1)
    (h : Summable (fun l=>(expand R (p l)).length*‖z l‖*B^(p l).length)) :
    Summable (fun t:expandedIndex R p=>‖expandedValue R p z v t‖) ∧
    (∑' t:expandedIndex R p,expandedValue R p z v t)=(∑' l,eval (replacement R v) (z l) (p l)) := by
  have hterm (l:L) (i:Fin (expand R (p l)).length) :
      ‖expandedValue R p z v ⟨l,i⟩‖≤‖z l‖*B^(p l).length :=
    expanded_term_norm R (p l) (z l) v B hB (fun m _ t ht=>hc m t ht) hBv _ (List.get_mem _ _)
  have hs : Summable (fun t:expandedIndex R p=>‖expandedValue R p z v t‖) := by
    apply (summable_sigma_of_nonneg (fun t:expandedIndex R p=>norm_nonneg (expandedValue R p z v t))).mpr
    refine ⟨fun _=>hasSum_fintype _ |>.summable,?_⟩
    simp only [tsum_fintype]
    apply Summable.of_nonneg_of_le (fun _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)) _ h
    intro l
    calc
      _≤∑ i:Fin (expand R (p l)).length, ‖z l‖*B^(p l).length := Finset.sum_le_sum (fun i _=>hterm l i)
      _=_:=by simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  refine ⟨hs,?_⟩
  change (∑' t : Σ l:L,Fin (expand R (p l)).length,expandedValue R p z v t) = _
  rw [hs.of_norm.tsum_sigma]
  simp only [tsum_fintype]
  apply tsum_congr
  intro l
  exact finite_read R (p l) (z l) v

end XuGap.ActualStationaryCountableCurvature948
end
#print axioms XuGap.ActualStationaryCountableCurvature948.finite_read
#print axioms XuGap.ActualStationaryCountableCurvature948.countable_read
