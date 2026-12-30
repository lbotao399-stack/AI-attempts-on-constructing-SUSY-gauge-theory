import CanonicalBlocks.OneMode

/-! Multiply finite expansions as lists, preserving repeated terms and the order of both blocks. Insert the sign of the original regrouping once. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

abbrev series (F : Type) := List (ℂ × List (F × Bool))

def join (z : ℂ) (u t : ℂ × List (F × Bool)) : ℂ × List (F × Bool) :=
  (z*t.1*u.1,u.2++t.2)

def combine (z : ℂ) (u v : series F) : series F :=
  v.flatMap fun t => u.map fun r => join z r t

omit [DecidableEq F] in
theorem combine_mem (z : ℂ) {u v : series F} {r : ℂ × List (F × Bool)}
    (e : r ∈ combine z u v) : ∃ b ∈ v, ∃ a ∈ u, join z a b = r := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp e
  exact ⟨b,hb,List.mem_map.mp h⟩

variable (i : F) (z : ℂ) (k : Normal) (v : series F)

omit [DecidableEq F] in
theorem evaluate_cons (t : ℂ × List (F × Bool)) :
    evaluate d j (t::v) = t.1 • action d j t.2 + evaluate d j v := rfl

omit [DecidableEq F] in
theorem evaluate_append (u : series F) :
    evaluate d j (u ++ v) = evaluate d j u + evaluate d j v := by
  simp only [evaluate,List.map_append,List.sum_append]

include K in
theorem prepend (t : ℂ × List (F × Bool)) (w : ∀ y ∈ t.2, i ≠ y.1) :
    evaluate d j ((terms i k).map (fun r => join z r t)) =
      z • modeOp c j i k (t.1 • action d j t.2) := by
  rw [map_smul,mode_action K i _ w,smul_smul,List.smul_sum,evaluate,List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => by
    simp only [Function.comp_apply,join,smul_smul])

include K in
theorem prepend_mode (foreign : ∀ t ∈ v, ∀ y ∈ t.2, i ≠ y.1) :
    evaluate d j (combine z (terms i k) v) =
      z • modeOp c j i k (evaluate d j v) := by
  induction v with
  | nil => simp [combine,evaluate]
  | cons t v ih =>
    change evaluate d j (((terms i k).map (fun r => join z r t)) ++ combine z (terms i k) v) = _
    rw [evaluate_append,prepend K i z k t (foreign t List.mem_cons_self),
      ih (fun u hu => foreign u (List.mem_cons_of_mem _ hu)),evaluate_cons,map_add,smul_add]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.series
#print axioms XuGap.CanonicalBlocks.join
#print axioms XuGap.CanonicalBlocks.combine
#print axioms XuGap.CanonicalBlocks.combine_mem
#print axioms XuGap.CanonicalBlocks.evaluate_cons
#print axioms XuGap.CanonicalBlocks.evaluate_append
#print axioms XuGap.CanonicalBlocks.prepend
#print axioms XuGap.CanonicalBlocks.prepend_mode
