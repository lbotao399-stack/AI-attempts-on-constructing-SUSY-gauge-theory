import TermSplit

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000


open Finset

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

/-- The first value is the total weak derivative on the localized test. -/
def extractMark (A : Finset (Finset ι)) (L : Finset ι) (d : V) (k : Finset ι → V) :=
  d - ∑ a ∈ A with Disjoint a L, k a

omit [DecidableEq ι] in
/-- Only strictly smaller sublists can be charged. -/
theorem strictly_smaller (I L a : Finset ι) (h : L ⊆ I) (hl : L.Nonempty)
    (ha : a ⊆ I) (hd : Disjoint a L) : a.card < I.card := by
  obtain ⟨i,hi⟩ := hl
  exact card_lt_card ⟨ha, fun hh => disjoint_left.mp hd (hh (h hi)) hi⟩

theorem extract_total (A : Finset (Finset ι)) (L : Finset ι) (k : Finset ι → V) :
    extractMark A L (∑ a ∈ A, k a) k = ∑ a ∈ A with ¬ Disjoint a L, k a := by
  unfold extractMark
  have p := sum_filter_add_sum_filter_not A (fun a => Disjoint a L) k
  rw [← p, add_sub_cancel_left]

theorem extract_local (A : Finset (Finset ι)) (L : Finset ι) (k j : Finset ι → V)
    (hj : ∀ a ∈ A, ¬ Disjoint a L → k a = j a) :
    extractMark A L (∑ a ∈ A, k a) k = ∑ a ∈ A with ¬ Disjoint a L, j a := by
  rw [extract_total]
  exact sum_congr rfl fun i h => hj _ (mem_filter.mp h).1 (mem_filter.mp h).2

theorem no_disjoint (A : Finset (Finset ι)) (I : Finset ι) (d : V) (k : Finset ι → V)
    (hi : ∀ a ∈ A, a ⊆ I ∧ a.Nonempty) : extractMark A I d k = d := by
  have h : A.filter (fun a => Disjoint a I) = ∅ := by
    ext a
    constructor
    swap
    · simp
    intro ha
    exfalso
    obtain ⟨hm, hd⟩ := mem_filter.mp ha
    obtain ⟨hs, i, he⟩ := hi _ hm
    exact disjoint_left.mp hd he (hs he)
  simp [extractMark, h]

variable {E : Type*} [NormedAddCommGroup E]

/-- Localizing the true product first costs only its error and the previous blocks. -/
theorem extract_error (A : Finset (Finset ι)) (L : Finset ι) (d : E)
    (k j z : Finset ι → E) (ε : ℝ) (δ : Finset ι → ℝ)
    (hj : ∀ a ∈ A, ¬ Disjoint a L → k a = j a)
    (hd : ‖d - ∑ a ∈ A, k a‖ ≤ ε)
    (he : ∀ a ∈ A, Disjoint a L → ‖z a - k a‖ ≤ δ a) :
    ‖extractMark A L d z - ∑ a ∈ A with ¬ Disjoint a L, j a‖ ≤
      ε + ∑ a ∈ A with Disjoint a L, δ a := by
  rw [← extract_local A L k j hj]
  unfold extractMark
  rw [sub_sub_sub_comm, ← sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add hd ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun a h =>
    he a (mem_filter.mp h).1 (mem_filter.mp h).2)

#print axioms Overlap.PhysicalDraw.extractMark
#print axioms Overlap.PhysicalDraw.strictly_smaller
#print axioms Overlap.PhysicalDraw.extract_total
#print axioms Overlap.PhysicalDraw.extract_local
#print axioms Overlap.PhysicalDraw.no_disjoint
#print axioms Overlap.PhysicalDraw.extract_error

end Overlap.PhysicalDraw
