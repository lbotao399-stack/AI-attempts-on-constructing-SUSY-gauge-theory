import Localized
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

open Finset
variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E]

theorem alternating (B : Finset ι) :
    ∑ L ∈ B.powerset, (-1 : ℤ)^L.card = if B = ∅ then 1 else 0 := by
  have z := prod_one_add (f := fun _ : ι => (-1 : ℤ)) B
  simp only [prod_const, add_neg_cancel] at z
  rw [← z]
  by_cases h : B = ∅
  · simp [h]
  · rw [if_neg h]
    exact zero_pow (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))

theorem disjoint_blocks (B A : Finset ι) :
    B.powerset.filter (fun L => Disjoint A L) = (B \ A).powerset := by
  ext L
  rw [mem_filter, mem_powerset, mem_powerset]
  constructor
  · intro h i hi
    exact mem_sdiff.mpr ⟨h.1 hi, fun ha => disjoint_left.mp h.2 ha hi⟩
  · intro h
    exact ⟨fun i hi => (mem_sdiff.mp (h hi)).1,
      disjoint_left.mpr fun i ha hi => (mem_sdiff.mp (h hi)).2 ha⟩

/-- A multiple mark has coefficient one precisely on blocks containing it. -/
theorem incidence_weight (B A : Finset ι) (hb : B.Nonempty) :
    ∑ L ∈ B.powerset with ¬ Disjoint A L, (-1 : ℤ)^(L.card+1) =
      if B ⊆ A then 1 else 0 := by
  have z := sum_filter_add_sum_filter_not B.powerset (fun L => Disjoint A L)
    (fun L => (-1 : ℤ)^L.card)
  rw [disjoint_blocks, alternating, alternating, if_neg hb.ne_empty] at z
  simp only [sdiff_eq_empty_iff_subset] at z
  simp only [pow_succ, mul_neg_one, sum_neg_distrib]
  exact (eq_neg_of_add_eq_zero_left z).symm

def meeting (S : Finset (Finset ι)) (L : Finset ι) (j : Finset ι → E) :=
  ∑ A ∈ S with ¬ Disjoint A L, j A

def allContaining (S : Finset (Finset ι)) (B : Finset ι) (j : Finset ι → E) :=
  ∑ A ∈ S with B ⊆ A, j A

theorem all_from_meeting (S : Finset (Finset ι)) (B : Finset ι)
    (hb : B.Nonempty) (j : Finset ι → E) :
    ∑ L ∈ B.powerset, ((-1 : ℤ)^(L.card+1)) • meeting S L j =
      allContaining S B j := by
  simp only [meeting, sum_filter, smul_sum]
  rw [sum_comm]
  unfold allContaining
  rw [sum_filter]
  refine sum_congr rfl fun A _ => ?_
  calc
    _ = (∑ L ∈ B.powerset with ¬ Disjoint A L, (-1 : ℤ)^(L.card+1)) • j A := by
      rw [sum_smul, sum_filter]
      apply sum_congr rfl
      intro L _
      by_cases h : Disjoint A L <;> simp [h]
    _ = _ := by rw [incidence_weight _ _ hb]; split <;> simp

theorem exact_from_all (S : Finset (Finset ι)) (B : Finset ι) (h : B ∈ S)
    (j : Finset ι → E) :
    allContaining S B j - ∑ A ∈ S with B ⊂ A, j A = j B := by
  have u : S.filter (fun A => B ⊂ A) =
      (S.filter (fun A => B ⊆ A)).erase B := by
    ext A
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨ha,hm⟩
      exact ⟨fun he => hm.2 (le_of_eq he), ha,hm.1⟩
    · rintro ⟨hne,ha,hs⟩
      exact ⟨ha,hs,fun ht => hne (Subset.antisymm ht hs)⟩
  rw [u, allContaining, sub_eq_iff_eq_add]
  exact (add_sum_erase _ j (mem_filter.mpr ⟨h, Subset.rfl⟩)).symm

#print axioms Overlap.PhysicalDraw.alternating
#print axioms Overlap.PhysicalDraw.disjoint_blocks
#print axioms Overlap.PhysicalDraw.incidence_weight
#print axioms Overlap.PhysicalDraw.meeting
#print axioms Overlap.PhysicalDraw.allContaining
#print axioms Overlap.PhysicalDraw.all_from_meeting
#print axioms Overlap.PhysicalDraw.exact_from_all

end Overlap.PhysicalDraw
