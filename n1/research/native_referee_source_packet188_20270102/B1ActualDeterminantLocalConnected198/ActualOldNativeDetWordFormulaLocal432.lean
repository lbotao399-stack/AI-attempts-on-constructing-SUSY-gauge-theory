import ActualOldNativeDetShiftDefectLocal432
import ActualOldNativeDetWordReadDistance432
/-! Original finite ordered determinant word, integral and covariance
negative-log coefficient determination on every literal read vertex.
Separate from any assertion of smoothness across branch thresholds. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeDetWordFormulaLocal432(A B:Matrix G G ℝ)(i j:G)(k:ℕ)(w:Fin k→G)
    (h:∀p∈i::List.ofFn w++[j],∀q∈i::List.ofFn w++[j],A p q=B p q):
    actualWindowOrderedWord432 A i j k w=actualWindowOrderedWord432 B i j k w:=by
  induction k generalizing i with
  | zero=>exact h i (by simp) j (by simp)
  | succ k ih=>
    rw [actualWindowOrderedWord432,actualWindowOrderedWord432]
    rw [h i (by simp) (w 0) (by simp [List.ofFn_succ])]
    congr 1
    apply ih
    intro p hp q hq
    apply h p _ q _
    · simpa only [List.ofFn_succ,List.cons_append,List.mem_cons] using Or.inr hp
    · simpa only [List.ofFn_succ,List.cons_append,List.mem_cons] using Or.inr hq
variable {E:Type}[Fintype E][DecidableEq E]
local notation "Col"=>E×Fin 3
theorem actualOldNativeDetWindowLabelFormulaLocal432(A B Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (i x:Col)(k:ℕ)(w:Fin k→Col)
    (hR:∀u,actualRtilde A O u i x=actualRtilde B O u i x)
    (hE:∀u,∀p∈actualFirstPhysicalDeterminantReads432 (.windowTail false i x k w),
      ∀q∈actualFirstPhysicalDeterminantReads432 (.windowTail false i x k w),actualDefect A O u p q=actualDefect B O u p q):
    actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail false i x k w)=
      actualFirstPhysicalDeterminantNegativeLog432 B Aflat O Oflat (.windowTail false i x k w):=by
  have hword(u:ℝ):actualFirstWindowResolventWord432 A O u i x k w=actualFirstWindowResolventWord432 B O u i x k w:=by
    unfold actualFirstWindowResolventWord432
    rw [hR u]
    congr 1
    apply actualOldNativeDetWordFormulaLocal432
    intro p hp q hq
    exact hE u p (by change p∈i::x::List.ofFn w++[i];simp only [List.cons_append,List.mem_cons] at hp ⊢;exact Or.inr hp)
      q (by change q∈i::x::List.ofFn w++[i];simp only [List.cons_append,List.mem_cons] at hq ⊢;exact Or.inr hq)
  change ((-1:ℝ)*(-1)^(k+1)/2)*(∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 A O u i x k w)=
    ((-1:ℝ)*(-1)^(k+1)/2)*(∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 B O u i x k w)
  exact congrArg (fun f:ℝ→ℝ=>((-1:ℝ)*(-1)^(k+1)/2)*(∫u in Ioi (0:ℝ),f u)) (funext hword)
theorem actualOldNativeDetWindowReferenceConstant432(A B Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (i x:Col)(k:ℕ)(w:Fin k→Col):
    actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail true i x k w)=
      actualFirstPhysicalDeterminantNegativeLog432 B Aflat O Oflat (.windowTail true i x k w):=rfl
theorem actualOldNativeDetCovLabelFormulaLocal432(A B Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (i:Col)(k:ℕ)(w:Fin k→Col)
    (hE:∀p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w),
      ∀q∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w),
      (A*actualSymCovariance A O-1) p q=(B*actualSymCovariance B O-1) p q):
    actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)=
      actualFirstPhysicalDeterminantNegativeLog432 B Aflat O Oflat (.covarianceTail i k w):=by
  change (-(-1:ℝ)^k/(2*((k+1:ℕ):ℝ)))*actualWindowOrderedWord432 (A*actualSymCovariance A O-1) i i k w=
    (-(-1:ℝ)^k/(2*((k+1:ℕ):ℝ)))*actualWindowOrderedWord432 (B*actualSymCovariance B O-1) i i k w
  exact congrArg (fun x:ℝ=>(-(-1:ℝ)^k/(2*((k+1:ℕ):ℝ)))*x) (actualOldNativeDetWordFormulaLocal432 _ _ i i k w hE)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWordFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowLabelFormulaLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowReferenceConstant432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCovLabelFormulaLocal432
