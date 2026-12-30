import Mathlib

/-! # Two segments that avoid a countable set, inside a convex open set

The proof is the one of `Set.Countable.isPathConnected_compl_of_one_lt_rank` in Mathlib, with the middle point close to the segment. -/

open Convex Set Metric

namespace SchwartzKernel

theorem exists_corner {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (h : 1 < Module.rank ℝ E) {Q s : Set E} (hQ : IsOpen Q) (hc : Convex ℝ Q) (hs : s.Countable) {a b : E} (ha : a ∈ Q) (hb : b ∈ Q)
    (has : a ∉ s) (hbs : b ∉ s) : ∃ m ∈ Q, [a -[ℝ] m] ⊆ Q \ s ∧ [b -[ℝ] m] ⊆ Q \ s := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨a, ha, ?_⟩
    simp [segment_same, ha, has]
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have Ia : c - x = a := by simp only [c, x]; module
  have Ib : c + x = b := by simp only [c, x]; module
  have x_ne_zero : x ≠ 0 := by simpa [x] using sub_ne_zero.2 hab.symm
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![x, y] := exists_linearIndependent_pair_of_one_lt_rank h x_ne_zero
  have A : Set.Countable {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_setOf_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c + x} ∩ s = ∅ := by simpa only [singleton_inter_eq_empty, mem_compl_iff, Ib] using hbs
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm
  have B : Set.Countable {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_setOf_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c - x} ∩ s = ∅ := by simpa only [singleton_inter_eq_empty, mem_compl_iff, Ia] using has
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    rw [sub_eq_add_neg _ x]
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  have cQ : c ∈ Q := by
    have := hc ha hb (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simpa [c, smul_add] using this
  have op : IsOpen {t : ℝ | c + t • y ∈ Q} := hQ.preimage (by fun_prop)
  obtain ⟨t, htQ, ht⟩ := ((A.union B).dense_compl ℝ).inter_open_nonempty _ op ⟨0, by simpa using cQ⟩
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_nonempty_iff_eq_empty] at ht
  refine ⟨c + t • y, htQ, fun z hz => ⟨hc.segment_subset ha htQ hz, fun q => ?_⟩, fun z hz => ⟨hc.segment_subset hb htQ hz, fun q => ?_⟩⟩
  · rw [← Ia] at hz; exact (Set.mem_empty_iff_false z).1 (ht.2 ▸ ⟨hz, q⟩)
  · rw [← Ib] at hz; exact (Set.mem_empty_iff_false z).1 (ht.1 ▸ ⟨hz, q⟩)

end SchwartzKernel
