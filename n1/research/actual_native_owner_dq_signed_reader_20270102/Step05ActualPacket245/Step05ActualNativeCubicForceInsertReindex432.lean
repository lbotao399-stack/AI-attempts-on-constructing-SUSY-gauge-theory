import Step05ActualNativeTensorForceKernel432

/-! Exact complete fixed-slot reindex for the original three numbered
cubic-force occurrences. No distinct-label assumption. Generic
read scalar can be replaced by the actual rooted weight. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I:Type}[Fintype I][DecidableEq I]

theorem rawTopNativeCubicForceInsertSum432(s:Fin 3)(i:I)(H:(Fin 3→I)→ℝ):
    (∑j:I,∑k:I,H (rawTopNativeCubicForceInsert432 s i j k))=
      ∑q:Fin 3→I,if q s=i then H q else 0:=by
  classical
  let E:(I×I)≃{q:Fin 3→I//q s=i}:={
    toFun:=fun u=>⟨rawTopNativeCubicForceInsert432 s i u.1 u.2,rawTopNativeCubicForceInsertOwn432 s i u.1 u.2⟩
    invFun:=fun q=>(q.1 (s.succAbove 0),q.1 (s.succAbove 1))
    left_inv:=by
      intro u
      rcases u with ⟨j,k⟩
      simp [rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove]
    right_inv:=by
      intro q
      apply Subtype.ext
      change rawTopNativeCubicForceInsert432 s i (q.1 (s.succAbove 0)) (q.1 (s.succAbove 1))=q.1
      unfold rawTopNativeCubicForceInsert432
      apply (Fin.insertNth_eq_iff).mpr
      refine ⟨q.2.symm,?_⟩
      funext a
      fin_cases a <;>rfl }
  have he:=Fintype.sum_equiv E (fun u:I×I=>H (rawTopNativeCubicForceInsert432 s i u.1 u.2))
    (fun q:{q:Fin 3→I//q s=i}=>H q.1) (fun _=>rfl)
  rw [Fintype.sum_prod_type] at he
  calc
    _=∑q:{q:Fin 3→I//q s=i},H q.1:=he
    _=_:=by
      symm
      conv_lhs => rw [←Finset.sum_filter,←Finset.sum_coe_sort]
      let U:{q:Fin 3→I//q∈Finset.univ.filter (fun q:Fin 3→I=>q s=i)}≃{q:Fin 3→I//q s=i}:=
        Equiv.subtypeEquivRight (fun _=>by simp)
      apply Fintype.sum_equiv U
      intro q
      rfl


theorem rawTopNativeCubicForceInsertProd432(s:Fin 3)(i j k:I)(H:I→ℝ):
    (∏t:Fin 3,H (rawTopNativeCubicForceInsert432 s i j k t))=H i*H j*H k:=by
  rw [Fin.prod_univ_succAbove _ s]
  simp [rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove,Fin.prod_univ_two]
  <;>ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceInsertSum432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceInsertProd432
