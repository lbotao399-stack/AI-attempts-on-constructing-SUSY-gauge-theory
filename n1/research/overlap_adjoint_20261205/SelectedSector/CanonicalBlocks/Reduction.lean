import CanonicalBlocks.AllModes

/-! All modes are substituted on the same ordered Wick representation. The only internal replacement cost is the half contact, with both orientations kept in their original order. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

include K in
theorem reduceModes_exact (m : List F) (w : List (F × Bool)) (e : coversModes m w) :
    evaluate d j (reduceModes m w) = action c j w := by
  induction m generalizing w with
  | nil =>
    rw [no_modes e]
    simp only [reduceModes,evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,one_smul,action,List.map_nil,ops_nil]
  | cons i m ih =>
    have foreign : ∀ t ∈ reduceModes m (away i w), ∀ y ∈ t.2, i ≠ y.1 :=
      fun t ht y hy => ((away_iff i w y).mp ((retained m (away i w) ht).1 hy)).2.symm
    rw [reduceModes,prepend_mode K i _ _ _ foreign,ih _ (covers_away e),grouped_action i w K]

include K in
theorem reduction (w : List (F × Bool)) :
    evaluate d j (reduce w) = action c j w := reduceModes_exact K _ _ (exact_modes w)

theorem mode_parity (m : List F) (w : List (F × Bool)) (e : coversModes m w)
    {u : ℂ × List (F × Bool)} (h : u ∈ reduceModes m w) :
    u.2.length % 2 = w.length % 2 := by
  induction m generalizing w u with
  | nil =>
    have eq : u = (1,[]) := List.mem_singleton.mp h
    rw [no_modes e,eq]
  | cons i m ih =>
    obtain ⟨t,ht,a,ha,rfl⟩ := combine_mem (sign i w) h
    have q := ih _ (covers_away e) ht
    have p := (mode_kept i w ha).2.2
    have len := bits_length i w
    change (a.2 ++ t.2).length % 2 = _
    rw [List.length_append]
    omega

theorem reduce_even (w : List (F × Bool)) (e : Even w.length)
    {u : ℂ × List (F × Bool)} (h : u ∈ reduce w) : Even u.2.length := by
  rw [Nat.even_iff,mode_parity _ w (exact_modes w) h]
  exact Nat.even_iff.mp e

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.reduceModes_exact
#print axioms XuGap.CanonicalBlocks.reduction
#print axioms XuGap.CanonicalBlocks.mode_parity
#print axioms XuGap.CanonicalBlocks.reduce_even
