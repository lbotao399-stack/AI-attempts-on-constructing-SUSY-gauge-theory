import ActualOldNativePhysicalHomogeneousPrice432

/-! Exact grouping of the total-order occurrence polynomial by
homogeneous derivative order, with all binomial multiplicities. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem actualOldSublistsFilterLength432 {A:Type}(p:List A)(k:ℕ):
    (p.sublists'.filter (fun d=>d.length=k))=p.sublistsLen k:=by
  induction p generalizing k with
  | nil=>cases k <;> simp
  | cons a p ih=>
    rw [List.sublists'_cons,List.filter_append,List.filter_map]
    cases k with
    | zero=>simpa [Function.comp_def] using ih 0
    | succ k=>
      simp only [Function.comp_def,List.length_cons,Nat.add_right_cancel_iff]
      rw [ih,ih,List.sublistsLen_succ_cons]

theorem actualOldListDegreeGrouping432 {A:Type}(l:List A)(degree:A→ℕ)(value:A→ℝ)(P:ℕ):
    (l.map (fun d=>if degree d<P then value d else 0)).sum=
      ∑k∈Finset.range P,((l.filter (fun d=>degree d=k)).map value).sum:=by
  classical
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.sum_cons,ih]
    have h:∀k:ℕ,(((a::l).filter (fun d=>degree d=k)).map value).sum=
      (if degree a=k then value a else 0)+((l.filter (fun d=>degree d=k)).map value).sum:=by
      intro k
      by_cases e:degree a=k <;> simp [e]
    simp_rw [h,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq,Finset.mem_range]

theorem actualOldPathTaylorDegreeDecomp432 {A:Type}(s:A→LiftVector)(p:List A)(P:ℕ)
    (f:LiftVector→ℝ)(r:LiftVector):
    actualOldPathTaylorPoly432 s p P f r=
      ∑k∈Finset.range P,actualOldPathHomogeneous432 s p k f r:=by
  rw [actualOldPathTaylorPolyOccurrences432,actualOldListDegreeGrouping432]
  simp_rw [actualOldSublistsFilterLength432,actualOldPathHomogeneous432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPathTaylorDegreeDecomp432
