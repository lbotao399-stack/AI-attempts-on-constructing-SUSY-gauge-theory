import ExactContacts.Short

/-!
# Arbitrary nested returns

Read the two derivative strings in path order, reversing the second.
A block may be removed wherever its direction occurs nowhere else.
The neighbouring directions can then coalesce. A separate no-winding
bound on each axis suffices.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder SectorGap.LocalOrder.Blocks
namespace ExactContacts

inductive Nested : Dirs → Prop
  | nil : Nested []
  | insert (a b : Dirs) (μ : Fin 4) (k : ℕ) (u : μ ∉ a) (v : μ ∉ b) (h : Nested (a ++ b)) :
      Nested (a ++ List.replicate k μ ++ b)

theorem Nested.reverse {d : Dirs} (h : Nested d) : Nested d.reverse := by
  induction h with
  | nil => exact .nil
  | insert a b μ k u v _ ih =>
    rw [List.reverse_append,List.reverse_append,List.reverse_replicate,← List.append_assoc]
    rw [List.reverse_append] at ih
    exact .insert _ _ _ _ (by simpa) (by simpa) ih

theorem Nested.map (e : Equiv.Perm (Fin 4)) {d : Dirs} (h : Nested d) :
    Nested (d.map e) := by
  induction h with
  | nil => exact .nil
  | insert a b μ k u v _ ih =>
    rw [List.map_append,List.map_append,List.map_replicate]
    rw [List.map_append] at ih
    exact .insert _ _ _ _ (by simpa [e.injective.eq_iff]) (by simpa [e.injective.eq_iff]) ih

theorem nested_chain (r : Dirs) (x y : Fin 4 → ℕ) (h : r.Nodup) :
    Nested (chain r x ++ (chain r y).reverse) := by
  induction r using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton r μ ih =>
    have e : μ ∉ r := fun t => List.disjoint_of_nodup_append h t (by simp)
    have p := Nested.insert (chain r x) (chain r y).reverse μ (x μ + y μ)
      (absent e x) (by simpa using absent e y) (ih (List.nodup_append.mp h).1)
    simpa only [chain_last,List.reverse_append,List.reverse_replicate,List.replicate_add,
      List.append_assoc] using p

theorem nested_common {d f : Dirs} (h : Common d f) : Nested (d ++ f.reverse) := by
  obtain ⟨r,p,u,v⟩ := h
  exact u.symm ▸ v.symm ▸ nested_chain r (fun i => d.count i) (fun i => f.count i)
    (p.nodup_iff.mpr (by decide))

def diagonalReturn (d : Dirs) : ℂ := ∏ μ : Fin 4, returns (d.count μ) 0 0

theorem diagonal_insert (a b : Dirs) (μ : Fin 4) (k : ℕ) (u : μ ∉ a) (v : μ ∉ b) :
    diagonalReturn (a ++ List.replicate k μ ++ b) = returns k 0 0 * diagonalReturn (a ++ b) := by
  unfold diagonalReturn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
    ← Finset.mul_prod_erase _ (fun ν => returns ((a ++ b).count ν) 0 0) (Finset.mem_univ μ)]
  simp only [List.count_append,List.count_replicate_self,List.count_eq_zero.mpr u,
    List.count_eq_zero.mpr v,zero_add,add_zero]
  rw [show returns 0 0 0 = 1 by simp [returns],one_mul]
  congr 1
  refine Finset.prod_congr rfl fun ν h => ?_
  simp [List.count_replicate,(Finset.mem_erase.mp h).1.symm]

theorem diagonal_kernel (d f : Dirs) :
    Blocks.kernel d f = (-1 : ℂ)^f.length * diagonalReturn (d ++ f.reverse) := by
  simp only [Blocks.kernel,axes,block,diagonalReturn,Fin.prod_univ_four,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,List.count_append,List.count_reverse]
  rw [length_counts f,pow_add,pow_add,pow_add]
  ring

variable {n : ℕ} [NeZero n]

theorem nested_diffs (U : Config n) {d : Dirs} (h : Nested d) (m : ∀ μ, d.count μ < n)
    (i j : Slot n) (e : i.1 = j.1) :
    spinDiffs U d i j = diagonalReturn d * (1 : Op n) i j := by
  induction h with
  | nil => simp [spinDiffs,diagonalReturn,returns]
  | insert a b μ k u v _ ih =>
    have t : k < n := by
      simpa [List.count_eq_zero.mpr u,List.count_eq_zero.mpr v] using m μ
    have s : ∀ ν, (a ++ b).count ν < n := by
      intro ν
      have g := m ν
      simp only [List.count_append] at g ⊢
      omega
    rw [spin_append,last_power,insert_axis U k t (fixed_diffs U u) (fixed_diffs U v) i j
      (by rw [e]),← spin_append,ih s,diagonal_insert a b μ k u v,mul_assoc]

theorem nested_kernel (U : Config n) (x : Site n) {d f : Dirs} (h : Nested (d ++ f.reverse))
    (m : ∀ μ, d.count μ + f.count μ < n) (α β : Fin 4) (i j : Fin 3) :
    pairAt U x (.gluino d α,i) (.gluino f β,j) = Wick.pairing (.gluino d α,i) (.gluino f β,j) := by
  have b : ∀ μ, (d ++ f.reverse).count μ < n := by simpa using m
  rw [pairAt,kernel_entry,nested_diffs U h b (x,α,i) (x,α,j) rfl]
  by_cases e : i = j <;> simp [Wick.pairing,Wick.metric,diagonal_kernel,Matrix.one_apply,e,mul_assoc]

end ExactContacts
