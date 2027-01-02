import CanonicalBlocks.Normal

/-! Replace an entire coordinate by its ordered antisymmetric terms and its scalar contact before acting on a suffix of other coordinates. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

def action (c : S → S → ℂ) (j : F × Bool ↪ S) (w : List (F × Bool)) :=
  ops c (w.map j) 1

def evaluate (c : S → S → ℂ) (j : F × Bool ↪ S) (v : List (ℂ × List (F × Bool))) :=
  (v.map (fun t => t.1 • action c j t.2)).sum

variable (i : F) (w : List (F × Bool)) (foreign : ∀ t ∈ w, i ≠ t.1)

omit [DecidableEq S] in
include K foreign in
theorem other_mode (b : Bool) :
    ∀ y ∈ w.map j, c (j (i,b)) y = d (j (i,b)) y := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  exact separate_mode K (foreign t ht)

include K foreign in
theorem one_op (b : Bool) :
    op c (j (i,b)) (action d j w) = action d j ((i,b)::w) :=
  same_on c d _ _ (other_mode K i w foreign b)

include K foreign in
theorem two_ops (b u : Bool) (ne : b ≠ u) :
    (op c (j (i,b)) * op c (j (i,u))) (action d j w) =
      action d j ((i,b)::(i,u)::w) + (1/2:ℂ) • action d j w := by
  have e := contact c d _ _ _ (other_mode K i w foreign b) (other_mode K i w foreign u)
  rw [half K (i := (i,b)) (k := (i,u)) rfl ne] at e
  exact e

include K foreign in
theorem mode_action (k : Normal) :
    modeOp c j i k (action d j w) =
      ((terms i k).map fun t => t.1 • action d j (t.2 ++ w)).sum := by
  cases k <;> simp only [modeOp,terms,List.map_nil,List.map_cons,List.sum_nil,
    List.sum_cons,List.nil_append,List.cons_append,add_zero,one_smul]
  · rfl
  · rfl
  · exact one_op K i w foreign true
  · exact one_op K i w foreign false
  · exact two_ops K i w foreign true false (by decide)
  · exact two_ops K i w foreign false true (by decide)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.action
#print axioms XuGap.CanonicalBlocks.evaluate
#print axioms XuGap.CanonicalBlocks.other_mode
#print axioms XuGap.CanonicalBlocks.one_op
#print axioms XuGap.CanonicalBlocks.two_ops
#print axioms XuGap.CanonicalBlocks.mode_action
