import ChargeLimit.Bulk.Tree

/-! Height increases along the tree. Transverse steps preserve the tree direction or expose a strictly earlier axis at a wrap. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def height (x : Lattice N) := ∑ i, (x i).val

lemma height_up (hx : x ≠ corner N) : height x < height (x + unitStep (dir x)) := by
  have hi := live hx
  have he : ((x + unitStep (N:=N) (dir x) : Lattice N) (dir x)).val =
      (x (dir x)).val + 1 := by
    rw [Pi.add_apply,unitStep,Pi.single_eq_same,ZMod.val_add,
      ZMod.val_one'' (show N.val ≠ 1 by omega),Nat.mod_eq_of_lt hi]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨dir x,Finset.mem_univ _,by rw [he]; omega⟩
  by_cases hj : j = dir x
  · rw [hj,he]
    omega
  rw [fixed_coord _ hj]

lemma forward (hx : x ≠ corner N) (hy : x + unitStep (dir x) ≠ corner N) :
    dir x ≤ dir (x + unitStep (dir x)) := by
  by_contra! he
  have hm := live hy
  rw [fixed_coord _ he.ne] at hm
  exact he.not_ge (first hx hm)

lemma transverse (hx : x ≠ corner N) (hy : x + unitStep j ≠ corner N) (hj : j ≠ dir x) :
    dir (x + unitStep j) = dir x ∨ (dir (x + unitStep j) = j ∧ j < dir x) := by
  have hm := live hx
  rw [← fixed_coord x hj.symm] at hm
  have hd := first hy hm
  by_cases h : dir (x + unitStep j) = j
  · exact Or.inr ⟨h,lt_of_le_of_ne (h ▸ hd) hj⟩
  have ht := live hy
  rw [fixed_coord _ h] at ht
  exact Or.inl (le_antisymm hd (first hx ht))

end ChargeLimit.Bulk
