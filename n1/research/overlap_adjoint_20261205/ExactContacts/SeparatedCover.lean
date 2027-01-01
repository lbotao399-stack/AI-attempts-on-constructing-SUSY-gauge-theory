import ExactContacts.LocalMass

/-! # A finite family of smooth separated majorants of one compact set -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi
open scoped ComplexOrder
namespace ExactContacts.Marked

abbrev Plateaux (d : ℝ) := {t : Test × Test // Profiles d t.1 t.2}

def level {d : ℝ} (t : Plateaux d) :=
  {p : E4 × E4 | 1/2 < (t.val.1 p.1).re * (t.val.2 p.2).re}

theorem level_open {d : ℝ} (t : Plateaux d) : IsOpen (level t) :=
  isOpen_lt continuous_const ((Complex.continuous_re.comp (t.val.1.continuous.comp
    continuous_fst)).mul (Complex.continuous_re.comp (t.val.2.continuous.comp continuous_snd)))

theorem level_cover {d : ℝ} (p : 0 < d) :
    interiorPairs d ⊆ ⋃ t : Plateaux d, level t := by
  rintro ⟨x,y⟩ ⟨⟨a,b⟩,h⟩
  have e : Separated d {x} {y} :=
    ⟨isCompact_singleton,isCompact_singleton,Set.singleton_subset_iff.mpr a,
      Set.singleton_subset_iff.mpr b,fun _ u _ v => by
        rw [Set.mem_singleton_iff.mp u,Set.mem_singleton_iff.mp v]; exact h⟩
  obtain ⟨f,g,t,s,r,_⟩ := e.enlarge p
  refine Set.mem_iUnion.mpr ⟨⟨(f,g),t⟩,?_⟩
  change (1:ℝ)/2 < (f x).re * (g y).re
  rw [s x rfl,r y rfl]
  norm_num

variable {P : Programme} {X : Auxiliary P} {i : ℕ} (N : ℕ) {K : Set (E4 × E4)}

theorem compact_family (c : IsCompact K) (s : K ⊆ interiorPairs X.d) :
    ∃ F : Finset (Plateaux X.d), ∀ i, Matched X i → ∀ N,
      localMass X i N K ≤ ∑ t ∈ F, 2 * ‖X.pair i N t.val.1 t.val.2‖ := by
  obtain ⟨F,h⟩ := c.elim_finite_subcover level level_open (s.trans (level_cover X.d_pos))
  refine ⟨F,fun i a N => ?_⟩
  have q (t : Plateaux X.d) : localMass X i N (level t) ≤
      2 * ‖X.pair i N t.val.1 t.val.2‖ := by
    rw [norm_re (pair_nonnegative N a t.property),pair_real_atoms N a t.property,Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_assoc]
    by_cases b : locations X N p ∈ level t
    · rw [Set.indicator_of_mem b]
      exact le_mul_of_one_le_left (atom_nonneg _ _ _ _)
        (by unfold level at b; simp only [Set.mem_setOf_eq] at b; linarith only [b])
    rw [Set.indicator_of_not_mem b]
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg
      (Complex.nonneg_iff.mp (t.property.left _)).1
      (Complex.nonneg_iff.mp (t.property.right _)).1)) (atom_nonneg _ _ _ _)
  refine le_trans ?_ (Finset.sum_le_sum fun t _ => q t)
  unfold localMass
  rw [Finset.sum_comm (s:=F)]
  refine Finset.sum_le_sum fun p _ => ?_
  have k (t : Plateaux X.d) (_ : t ∈ F) : 0 ≤
      (level t).indicator (fun _ => atom X i N p) (locations X N p) :=
    Set.indicator_nonneg (fun _ _ => atom_nonneg _ _ _ _) _
  by_cases b : locations X N p ∈ K
  · obtain ⟨t,u,v⟩ := Set.mem_iUnion₂.mp (h b)
    refine le_trans ?_ (Finset.single_le_sum k u)
    rw [Set.indicator_of_mem b,Set.indicator_of_mem v]
  rw [Set.indicator_of_not_mem b]
  exact Finset.sum_nonneg k

end ExactContacts.Marked
