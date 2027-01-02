import ExactContacts.Joint

/-!
# Removing the winding restriction uniformly over the large period

The period need not be monotone. The same cutoff works on an
entire level, also when taking a common subsequence for both tori.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi
namespace ExactContacts.Box

variable {tr : Trajectory} (b : Box tr)

theorem common_length :
    ∃ d : ℝ, 0 < d ∧ d ≤ b.d ∧ ∀ i, d ≤ tr.side i := by
  obtain ⟨m,h⟩ := eventually_atTop.1 (tr.side_lim.eventually_ge_atTop b.d)
  obtain ⟨j,_,s⟩ := (Finset.range (m+1)).exists_min_image tr.side ⟨0,by simp⟩
  refine ⟨min b.d (tr.side j),lt_min b.pos (tr.side_pos j),min_le_left _ _,fun i => ?_⟩
  rcases lt_or_ge i m with t|t
  · exact (min_le_right _ _).trans (s _ (Finset.mem_range.mpr (by omega)))
  exact (min_le_left _ _).trans (h i t)

theorem uniform_width (k : ℕ) : ∀ᶠ N in atTop, ∀ i, k < b.width i N := by
  obtain ⟨d,p,f,g⟩ := b.common_length
  have u : Tendsto (fun N => (k:ℝ) * tr.a N) atTop (nhds 0) := by
    simpa using tr.a_lim.const_mul (k:ℝ)
  filter_upwards [u.eventually (gt_mem_nhds p)] with N h i
  have x : (k:ℝ) < (tr.lattice i N).n := by
    apply lt_of_mul_lt_mul_right _ (tr.a_pos N).le
    rw [tr.lattice_side]
    exact lt_of_lt_of_le h (g i)
  have y : (k:ℝ) < (b.lattice N).n := by
    apply lt_of_mul_lt_mul_right _ (tr.a_pos N).le
    rw [b.side]
    exact lt_of_lt_of_le h f
  exact lt_min (by exact_mod_cast x) (by exact_mod_cast y)

theorem uniform_rows (k : ℕ) :
    ∀ᶠ N in atTop, ∀ i, ∀ R : Renormalization tr, ∀ V ∈ Label.dim k,
      (b.rows R).ren i N V = (chosen R).ren i N V ∧
        (ordinary (b.rows R)).ren i N V = (ordinary (chosen R)).ren i N V := by
  filter_upwards [b.uniform_width k] with N w i R V h
  have u := w i
  have e : (b.rows R).ren i N V = (chosen R).ren i N V :=
    screened_same b.width (chosen_twice R) (i := i) (N := N) (by omega) h
  exact ⟨e,Finsupp.ext fun γ => by rw [ordinary_row,e,ordinary_row]⟩

end ExactContacts.Box
