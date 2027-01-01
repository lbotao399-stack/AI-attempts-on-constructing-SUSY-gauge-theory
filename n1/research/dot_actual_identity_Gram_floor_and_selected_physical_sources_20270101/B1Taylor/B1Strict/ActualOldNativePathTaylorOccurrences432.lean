import ActualOldNativePhysicalSignedPathTaylor432
import Mathlib.Data.List.Sublists

/-! The total-order path Taylor truncation is exactly the finite
sum over the original ordered subpath occurrences with length
below P. Repeated axis labels remain distinct occurrences. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851

theorem actualOldPathTaylorPolyOccurrences432 {A:Type}(s:A→LiftVector)
    (p:List A)(P:ℕ)(f:LiftVector→ℝ)(r:LiftVector):
    actualOldPathTaylorPoly432 s p P f r=
      (p.sublists'.map (fun d=>if d.length<P then
        actualOldPathOrderedDiff432 s d.reverse f r else 0)).sum:=by
  induction p generalizing P f with
  | nil=>
    cases P with
    | zero=>simp [actualOldPathTaylorPoly432,Function.comp_def]
    | succ P=>simp [actualOldPathTaylorPoly432,actualOldPathOrderedDiff432]
  | cons μ p ih=>
    cases P with
    | zero=>simp [actualOldPathTaylorPoly432,Function.comp_def]
    | succ P=>
      rw [actualOldPathTaylorPoly432,ih,ih,List.sublists'_cons,List.map_append,List.sum_append]
      congr 1
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro d hd
      simp only [Function.comp_apply,List.length_cons,Nat.add_lt_add_iff_right,List.reverse_cons]
      rw [←actualOldPathOrderedAppend432]
      rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPathTaylorPolyOccurrences432
