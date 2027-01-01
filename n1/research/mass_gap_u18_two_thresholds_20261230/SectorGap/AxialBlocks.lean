import SectorGap.AxialSandwich

/-!
# Contact matrix for derivatives grouped by coordinate

The two strings may use any common order of the four directions.
Blocks can be absent on either side. No upper bound on the degree
is imposed apart from excluding winding in each direction separately.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
open scoped Matrix
namespace SectorGap.LocalOrder.Blocks

abbrev Dirs := List (Fin 4)

def chain (r : Dirs) (a : Fin 4 → ℕ) : Dirs :=
  r.flatMap fun μ => List.replicate (a μ) μ

def axes : Dirs := [0,1,2,3]

def Common (ds es : Dirs) : Prop :=
  ∃ r : Dirs, r.Perm axes ∧
    ds = chain r (fun μ => ds.count μ) ∧ es = chain r (fun μ => es.count μ)

def kernel (ds es : Dirs) : ℂ :=
  (axes.map fun μ => block (ds.count μ) (es.count μ)).prod

theorem chain_last (r : Dirs) (μ : Fin 4) (a : Fin 4 → ℕ) :
    chain (r ++ [μ]) a = chain r a ++ List.replicate (a μ) μ := by
  simp [chain]

theorem absent {r : Dirs} {μ : Fin 4} (h : μ ∉ r) (a : Fin 4 → ℕ) : μ ∉ chain r a := by
  intro m
  obtain ⟨ν,v,p⟩ := List.mem_flatMap.mp m
  have t := (List.mem_replicate.mp p).2
  exact h (t.symm ▸ v)

variable {n : ℕ} [NeZero n] (U : Config n)

theorem contact_chain (r : Dirs) (a b : Fin 4 → ℕ) (d : r.Nodup)
    (h : ∀ μ, a μ + b μ < n) (i j : Slot n) (e : i.1 = j.1) :
    (spinDiffs U (chain r a) * (contact (n := n)) * (spinDiffs U (chain r b))ᵀ) i j =
      (r.map fun μ => block (a μ) (b μ)).prod * contact i j := by
  induction r using List.reverseRecOn with
  | nil => simp [chain,spinDiffs]
  | append_singleton r μ ih =>
    have k : μ ∉ r := fun m => List.disjoint_of_nodup_append d m (by simp)
    rw [chain_last,chain_last,strip U _ _ (h μ) (absent k a) (absent k b) i j e,
      ih (List.nodup_append.mp d).1,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton]
    ring

theorem contact_box {ds es : Dirs} (c : Common ds es)
    (m : ∀ μ, ds.count μ + es.count μ < n)
    (i j : Slot n) (e : i.1 = j.1) :
    (spinDiffs U ds * (contact (n := n)) * (spinDiffs U es)ᵀ) i j =
      kernel ds es * contact i j := by
  obtain ⟨r,p,u,v⟩ := c
  have k := contact_chain U r (fun μ => ds.count μ) (fun μ => es.count μ)
    (p.nodup_iff.mpr (by decide)) m i j e
  rw [← u,← v,(p.map (fun μ => block (ds.count μ) (es.count μ))).prod_eq] at k
  exact k

theorem contact_kernel {ds es : Dirs} (c : Common ds es) (h : ds.length + es.length < n)
    (i j : Slot n) (e : i.1 = j.1) :
    (spinDiffs U ds * (contact (n := n)) * (spinDiffs U es)ᵀ) i j =
      kernel ds es * contact i j :=
  contact_box U c (fun _ =>
    lt_of_le_of_lt (Nat.add_le_add (List.count_le_length ..) (List.count_le_length ..)) h) i j e

theorem repetitions (r : Dirs) (a : Fin 4 → ℕ) (p : r.Perm axes) (μ : Fin 4) :
    (chain r a).count μ = a μ := by
  suffices h : ∀ s : Dirs, s.Nodup → (chain s a).count μ = if μ ∈ s then a μ else 0 by
    rw [h r (p.nodup_iff.mpr (by decide)),if_pos (p.mem_iff.mpr (by fin_cases μ <;> decide))]
  intro s d
  induction s with
  | nil => simp [chain]
  | cons ν s ih =>
    have z := List.nodup_cons.mp d
    change (List.replicate (a ν) ν ++ chain s a).count μ = _
    rw [List.count_append,ih z.2]
    by_cases e : μ = ν
    · subst ν; simp [z.1]
    simp [List.count_replicate,e,Ne.symm e]

theorem common_chains (r : Dirs) (a b : Fin 4 → ℕ) (p : r.Perm axes) :
    Common (chain r a) (chain r b) :=
  ⟨r,p,by simp_rw [repetitions r a p],by simp_rw [repetitions r b p]⟩

end SectorGap.LocalOrder.Blocks

#print axioms SectorGap.LocalOrder.Blocks.contact_chain
#print axioms SectorGap.LocalOrder.Blocks.contact_box
#print axioms SectorGap.LocalOrder.Blocks.contact_kernel
#print axioms SectorGap.LocalOrder.Blocks.common_chains
