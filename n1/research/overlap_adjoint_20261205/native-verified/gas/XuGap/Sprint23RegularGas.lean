import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Finite intersection gas at fixed output links, after the common Wick sum.
The index distinguishes entries even if their enlarged supports coincide. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I V R : Type*} [DecidableEq V] [CommRing R]
variable (X : I → Finset V)

/-- Keep exactly the components avoiding a selected support. -/
def free (A : Finset I) (D : Finset V) : Finset I :=
  A.filter fun i => Disjoint (X i) D

def hits (A : Finset I) (x : V) : Finset I := A.filter fun i => x ∈ X i

def packs (B : Finset I) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (X i) (X j)

open Classical in
def gas (a : I → R) (A : Finset I) : R :=
  ∑ B ∈ A.powerset, if packs X B then ∏ i ∈ B, a i else 0

theorem free_union (A : Finset I) (D E : Finset V) :
    free X (free X A D) E = free X A (D ∪ E) := by
  ext i
  simp [free, disjoint_union_right, and_assoc]

theorem free_single (A : Finset I) (x : V) (D : Finset V) (hx : x ∈ D) :
    free X (free X A {x}) D = free X A D := by
  rw [free_union, union_eq_right.mpr (singleton_subset_iff.mpr hx)]

theorem packs_insert [DecidableEq I] {A B : Finset I} {i : I}
    (hi : i ∉ A) (hb : B ⊆ A) :
    packs X (insert i B) ↔ packs X B ∧ B ⊆ free X A (X i) := by
  constructor
  · intro h
    exact ⟨fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk),
      fun j hj => mem_filter.mpr ⟨hb hj, h j (mem_insert_of_mem hj) i
        (mem_insert_self _ _) (by rintro rfl; exact hi (hb hj))⟩⟩
  · rintro ⟨h, hf⟩ j hj k hk hne
    rcases mem_insert.mp hj with rfl | hjB <;> rcases mem_insert.mp hk with rfl | hkB
    · exact (hne rfl).elim
    · exact (mem_filter.mp (hf hkB)).2.symm
    · exact (mem_filter.mp (hf hjB)).2
    · exact h j hjB k hkB hne

theorem gas_insert [DecidableEq I] (a : I → R) {A : Finset I} {i : I} (hi : i ∉ A) :
    gas X a (insert i A) = gas X a A + a i * gas X a (free X A (X i)) := by
  classical
  have miss : ∀ B ∈ A.powerset, i ∉ B :=
    fun _ h => fun hm => hi ((mem_powerset.mp h) hm)
  have hd : Disjoint A.powerset (A.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro B hb he
    obtain ⟨C, _, rfl⟩ := mem_image.mp he
    exact miss _ hb (mem_insert_self _ _)
  have hj : Set.InjOn (insert i) (A.powerset : Set (Finset I)) := by
    intro B hb C hc h
    simpa [miss B hb, miss C hc] using congrArg (fun S : Finset I => S.erase i) h
  have hf : (free X A (X i)).powerset =
      A.powerset.filter fun B => B ⊆ free X A (X i) := by
    ext B
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (filter_subset _ _), h⟩, And.right⟩
  unfold gas
  rw [powerset_insert, sum_union hd, sum_image hj, hf, sum_filter, mul_sum]
  congr 1
  refine sum_congr rfl fun B hb => ?_
  rw [packs_insert X hi (mem_powerset.mp hb), prod_insert (miss B hb)]
  by_cases h : B ⊆ free X A (X i) <;> simp [h, mul_ite]

/-- The mutually exclusive alternatives at one site. No independence at a common hit. -/
theorem gas_site (a : I → R) (A : Finset I) (x : V) :
    gas X a A = gas X a (free X A {x}) +
      ∑ i ∈ hits X A x, a i * gas X a (free X A (X i)) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : (hits X A x).Nonempty
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨ha, h⟩ := mem_filter.mp hi
      have hrecur := ih (A.erase i) (erase_ssubset ha)
      generalize hB : A.erase i = B at hrecur
      have him : i ∉ B := by rw [← hB]; simp
      have he : A = insert i B := by rw [← hB, insert_erase ha]
      rw [he]
      have hf : free X (insert i B) {x} = free X B {x} := by
        simp [free, filter_insert, h]
      have ht : hits X (insert i B) x = insert i (hits X B x) := by
        simp [hits, filter_insert, h]
      have hex : ∀ j, x ∈ X j → free X (insert i B) (X j) = free X B (X j) := by
        intro j hj
        have hh : ¬ Disjoint (X i) (X j) := fun hd => disjoint_left.mp hd h hj
        simp [free, filter_insert, hh]
      have eq : (∑ j ∈ hits X B x, a j * gas X a (free X (insert i B) (X j))) =
          ∑ j ∈ hits X B x, a j * gas X a (free X B (X j)) := by
        exact sum_congr rfl fun j hj => congrArg (fun S => a j * gas X a S)
          (hex j (mem_filter.mp hj).2)
      rw [gas_insert X a him, hrecur, hf, ht, sum_insert (by simp [hits, him]), hex i h, eq]
      ring
    · have hf : free X A {x} = A := by
        refine filter_true_of_mem ?_
        intro i hi
        exact disjoint_singleton_right.mpr fun h => hn ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
      rw [hf, not_nonempty_iff_eq_empty.mp hn, sum_empty, add_zero]

end XuGap.Sprint23
#print axioms XuGap.Sprint23.free
#print axioms XuGap.Sprint23.hits
#print axioms XuGap.Sprint23.packs
#print axioms XuGap.Sprint23.gas
#print axioms XuGap.Sprint23.free_union
#print axioms XuGap.Sprint23.free_single
#print axioms XuGap.Sprint23.packs_insert
#print axioms XuGap.Sprint23.gas_insert
#print axioms XuGap.Sprint23.gas_site
