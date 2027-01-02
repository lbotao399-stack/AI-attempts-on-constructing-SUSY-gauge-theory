import ActualOldNativeDetTailHalfWordShell432
import Mathlib.Data.List.OfFn
/-! Every retained scalar vertex of the original closed ordered determinant
word is within its literal travel length, including repeated vertices. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeDetWordReadDistance432(d:G→G→ℝ)(hd:∀i j,0≤d i j)
    (hzero:∀i,d i i=0)(htri:∀i j k,d i j≤d i k+d k j)
    (i j:G)(k:ℕ)(w:Fin k→G)(p:G)(hp:p∈i::List.ofFn w++[j]):
    d i p≤actualOldNativeDetWordDistance432 d i j k w:=by
  induction k generalizing i with
  | zero=>
    have hp0:p=i∨p=j:=by simpa using hp
    rw [actualOldNativeDetWordDistance432]
    rcases hp0 with h|h
    · subst p;rw [hzero];exact hd i j
    · subst p;exact le_rfl
  | succ k ih=>
    rw [List.ofFn_succ] at hp
    simp only [List.cons_append,List.mem_cons] at hp
    rw [actualOldNativeDetWordDistance432]
    rcases hp with h|h
    · subst p
      rw [hzero]
      exact add_nonneg (hd i _) (actualOldNativeDetWordDistanceNonneg432 d hd _ _ _ _)
    · have hh:p∈w 0::List.ofFn (fun a:Fin k=>w a.succ)++[j]:=by
        simpa only [List.cons_append,List.mem_cons] using h
      exact (htri i p (w 0)).trans (add_le_add (le_refl _) (ih (w 0) (fun a=>w a.succ) hh))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWordReadDistance432
