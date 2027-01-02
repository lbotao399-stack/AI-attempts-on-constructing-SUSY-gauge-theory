import LatticeDag.XiSymmetry

/-!
# A dichotomy with common axes for a countable family

First extract a common cutoff sequence at every period. Then
extract the period sequence for the resulting limits. Compactify
the norm by truncation at one. The untruncated numbers need have
neither a bound nor a limit.
-/

noncomputable section
open Filter Topology LatticeDag.Xi
namespace ExactContacts.Marked

variable {J : Type} [Countable J]

theorem double_subsequence (a : J → ℕ → ℕ → Set.Icc (0:ℝ) 1) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      ∀ j, ∃ b : ℕ → ℝ, ∃ x : ℝ, 0 ≤ x ∧ Tendsto b atTop (𝓝 x) ∧
        ∀ i, Tendsto (fun N => (a j (q i) (e N)).val) atTop (𝓝 (b i)) := by
  obtain ⟨B,e,he,h⟩ := CompactSpace.tendsto_subseq
    (fun N (k : ℕ × J) => a k.2 k.1 N)
  obtain ⟨X,q,hq,g⟩ := CompactSpace.tendsto_subseq (fun i (j : J) => B (i,j))
  refine ⟨q,e,hq,he,fun j => ⟨fun i => (B (q i,j)).val,(X j).val,(X j).property.1,
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp g j),fun i => ?_⟩⟩
  exact (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp h (q i,j))

theorem common_axes (F : J → ℕ → ℕ → ℂ) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ ∀ j,
      Tiny (fun i N => F j (q i) (e N)) ∨
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ ‖F j (q i) (e N)‖ := by
  let a (j : J) (i N : ℕ) : Set.Icc (0:ℝ) 1 :=
    ⟨min ‖F j i N‖ 1,le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩
  obtain ⟨q,e,hq,he,h⟩ := double_subsequence a
  refine ⟨q,e,hq,he,fun j => ?_⟩
  obtain ⟨b,x,p,u,v⟩ := h j
  rcases p.eq_or_lt with rfl | w
  · left
    intro ε t
    filter_upwards [u.eventually (gt_mem_nhds (lt_min t zero_lt_one))] with i hi
    filter_upwards [(v i).eventually (gt_mem_nhds hi)] with N hn
    rcases min_lt_iff.mp hn with r | r
    · exact r.trans_le (min_le_left _ _)
    exact (not_lt.mpr (min_le_right _ _) r).elim
  right
  refine ⟨x/2,half_pos w,?_⟩
  filter_upwards [u.eventually (lt_mem_nhds (half_lt_self w))] with i hi
  filter_upwards [(v i).eventually (lt_mem_nhds hi)] with N hn
  exact hn.le.trans (min_le_left _ _)

end ExactContacts.Marked
