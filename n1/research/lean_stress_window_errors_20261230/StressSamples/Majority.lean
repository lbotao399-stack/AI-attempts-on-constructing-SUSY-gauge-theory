import StressSamples.Average

/-! A finite rule for an unlabeled strict majority. A tied or empty block is never used. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {ι : Type*} [Fintype ι] [Nonempty ι]
open Finset
open scoped Classical

def Major (s : Finset ι) : Prop := Fintype.card ι < 2*s.card

theorem full_major : Major (univ : Finset ι) := by
  rw [Major, card_univ]
  have : 0 < Fintype.card ι := Fintype.card_pos
  omega

omit [Nonempty ι] in
theorem major_ne {s : Finset ι} (h : Major s) : s.Nonempty := by
  rw [Major] at h
  rw [← card_pos]
  omega

omit [Nonempty ι] in
theorem major_meet {s t : Finset ι} (hs : Major s) (ht : Major t) :
    ∃ i, i ∈ s ∧ i ∈ t := by
  have h := card_union_add_card_inter s t
  have b := card_le_univ (s ∪ t)
  rw [Major] at hs ht
  have p : 0 < (s ∩ t).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp p
  exact ⟨i,mem_inter.mp hi⟩

def diameter (a : ι → ℂ) (s : Finset ι) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun i => s.sup' h fun j => dist (a i) (a j)) else 0

omit [Fintype ι] [Nonempty ι] in
theorem diameter_le (a : ι → ℂ) {s : Finset ι} (h : s.Nonempty) (R : ℝ) :
    diameter a s ≤ R ↔ ∀ i ∈ s, ∀ j ∈ s, dist (a i) (a j) ≤ R := by
  simp only [diameter,dif_pos h,Finset.sup'_le_iff]

theorem choose_block (a : ι → ℂ) :
    ∃ s : Finset ι, Major s ∧ ∀ t : Finset ι, Major t → diameter a s ≤ diameter a t := by
  let U := (univ : Finset (Finset ι)).filter Major
  have hu : U.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,full_major⟩⟩
  obtain ⟨s,hs,step⟩ := exists_min_image U (diameter a) hu
  exact ⟨s,(mem_filter.mp hs).2,fun t ht => step t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

def smallest (a : ι → ℂ) := Classical.choose (choose_block a)

theorem smallest_major (a : ι → ℂ) : Major (smallest a) :=
  (Classical.choose_spec (choose_block a)).1

def representativeIndex (a : ι → ℂ) : ι :=
  Classical.choose (major_ne (smallest_major a))

def trimmed (a : ι → ℂ) := a (representativeIndex a)

theorem trimmed_error (a : ι → ℂ) (v : ℂ) {δ : ℝ}
    {s : Finset ι} (hs : Major s) (good : ∀ i ∈ s, dist (a i) v ≤ δ) :
    dist (trimmed a) v ≤ 3 * δ := by
  have bound : diameter a s ≤ 2 * δ := by
    refine (diameter_le a (major_ne hs) _).2 fun i hi j hj => ?_
    have h := dist_triangle (a i) v (a j)
    rw [dist_comm v] at h
    linarith [good i hi,good j hj]
  have m := smallest_major a
  have best : diameter a (smallest a) ≤ diameter a s :=
    (Classical.choose_spec (choose_block a)).2 s hs
  have h := (diameter_le a (major_ne m) _).mp (best.trans bound)
  obtain ⟨i,hi,gi⟩ := major_meet m hs
  have hr : representativeIndex a ∈ smallest a := Classical.choose_spec (major_ne m)
  have h1 : dist (trimmed a) (a i) ≤ 2 * δ := h _ hr i hi
  exact (dist_triangle _ (a i) v).trans (by linarith [good i gi])

#print axioms StressSamples.Major
#print axioms StressSamples.full_major
#print axioms StressSamples.major_ne
#print axioms StressSamples.major_meet
#print axioms StressSamples.diameter
#print axioms StressSamples.diameter_le
#print axioms StressSamples.choose_block
#print axioms StressSamples.smallest
#print axioms StressSamples.smallest_major
#print axioms StressSamples.representativeIndex
#print axioms StressSamples.trimmed
#print axioms StressSamples.trimmed_error

end StressSamples
