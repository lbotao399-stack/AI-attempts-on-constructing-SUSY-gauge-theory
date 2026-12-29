import XuGap.Sprint05TightBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The two external slots are counted literally, including coincident marks. -/

open Finset

namespace XuGap.Sprint05

variable {V E : Type*} [DecidableEq V]

def hit (A : Finset V) (x : V) : ℕ := if x ∈ A then 1 else 0

def split (A : Finset V) (x y : V) : ℕ := if hit A x = hit A y then 0 else 1

def Primitive (u v : E → V) (G : Finset E) (a b : V) : Prop :=
  ∀ A : Finset V, A.Nonempty → (∃ x, x ∉ A) →
    4 ≤ (∑ e ∈ G, split A (u e) (v e)) + hit A a + hit A b

variable {u v : E → V} {F G : Finset E} {a b : V}

theorem degree_identity (u v : E → V) (F : Finset E) (A : Finset V) :
    (∑ e ∈ F, (hit A (u e) + hit A (v e))) =
      (∑ e ∈ F, split A (u e) (v e)) + 2 * (inside u v F A).card := by
  have h (e : E) : hit A (u e) + hit A (v e) =
      split A (u e) (v e) + 2 * (if u e ∈ A ∧ v e ∈ A then 1 else 0) := by
    by_cases hx : u e ∈ A <;> by_cases hy : v e ∈ A <;> simp [split, hit, hx, hy]
  simp [h, sum_add_distrib, ← mul_sum, inside, ← sum_filter]
  exact Nat.mul_comm _ _

theorem tight_partition [Fintype V] (h : Sparse u v F) :
    ∃ P : Finset (Finset V), (∀ A ∈ P, Tight u v F A) ∧
      (∀ A ∈ P, ∀ x y, Tied u v F x y → hit A x = hit A y) ∧
      ∀ x, (∑ A ∈ P, hit A x) = 1 := by
  classical
  choose S ht hs using exists_tight_class h
  let P := univ.image S
  have hr := tied_equivalence h
  have heq (x y : V) (hty : Tied u v F x y) : S x = S y := by
    ext z
    rw [hs, hs]
    exact ⟨hr.trans (hr.symm hty), hr.trans hty⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    exact ht x
  · intro A hA x y hxy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hA
    have hi : x ∈ S z ↔ y ∈ S z := by
      rw [hs, hs]
      exact ⟨fun hx => hr.trans hx hxy, fun hy => hr.trans hy (hr.symm hxy)⟩
    simp only [hit, hi]
  · intro x
    have hx : S x ∈ P := mem_image_of_mem _ (mem_univ _)
    rw [sum_eq_single_of_mem (S x) hx]
    · simp [hit, hs, hr.refl]
    · intro A hA hn
      obtain ⟨y, _, rfl⟩ := mem_image.mp hA
      exact if_neg (fun hm => hn (heq y x ((hs y x).mp hm)))

/-- Every non-full sparse prefix of a primitive matching has an eligible next pair.
No global choice of a first spanning tree occurs. -/
theorem extend_primitive [Fintype V] [DecidableEq E] (h : Sparse u v F)
    (hs : F ⊆ G) (hp : Primitive u v G a b)
    (hlt : F.card + 2 < 2 * Fintype.card V) :
    ∃ e ∈ G, e ∉ F ∧ Sparse u v (insert e F) := by
  classical
  by_contra hh
  obtain ⟨P, ht, hconst, hsum⟩ := tight_partition h
  have hblk (A : Finset V) (ha : A ∈ P) :
      4 * A.card ≤ (∑ e ∈ F, (hit A (u e) + hit A (v e))) + hit A a + hit A b := by
    have hne : ∃ x, x ∉ A := by
      by_contra! hall
      have hA : A = univ := eq_univ_of_forall hall
      have hd := (ht A ha).2
      have hc : (inside u v F A).card ≤ F.card := card_le_card (filter_subset _ _)
      rw [hA, card_univ] at hd
      rw [hA] at hc
      omega
    have hcut := hp A (ht A ha).1 hne
    have hedge : (∑ e ∈ F, split A (u e) (v e)) = ∑ e ∈ G, split A (u e) (v e) := by
      refine sum_subset hs ?_
      intro e heg hef
      have hno : Tied u v F (u e) (v e) := by
        by_contra hn
        exact hh ⟨e, heg, hef, (sparse_insert_iff h hef).mpr hn⟩
      exact if_pos (hconst A ha _ _ hno)
    rw [degree_identity, hedge]
    have ht' := (ht A ha).2
    omega
  have hc : (∑ A ∈ P, A.card) = Fintype.card V := by
    calc
      _ = ∑ A ∈ P, ∑ x : V, hit A x := by
        refine sum_congr rfl fun A _ => ?_
        simp [hit, ← sum_filter]
      _ = _ := by rw [sum_comm]; simp [hsum]
  have hd : (∑ A ∈ P, ∑ e ∈ F, (hit A (u e) + hit A (v e))) = F.card * 2 := by
    rw [sum_comm]
    simp [sum_add_distrib, hsum]
  have hle := sum_le_sum hblk
  rw [← mul_sum, hc, sum_add_distrib, sum_add_distrib, hd, hsum, hsum] at hle
  omega

theorem complete_primitive [Fintype V] [DecidableEq E] (h : Sparse u v F)
    (hs : F ⊆ G) (hp : Primitive u v G a b) (k : ℕ)
    (hk : F.card + 2 + k ≤ 2 * Fintype.card V) :
    ∃ B : Finset E, F ⊆ B ∧ B ⊆ G ∧ Sparse u v B ∧ B.card = F.card + k := by
  induction k with
  | zero => exact ⟨F, Subset.rfl, hs, h, rfl⟩
  | succ k ih =>
    obtain ⟨B, hfb, hbg, hb, he⟩ := ih (by omega)
    obtain ⟨e, heg, heb, hi⟩ := extend_primitive hb hbg hp (by omega)
    refine ⟨insert e B, hfb.trans (subset_insert _ _), insert_subset heg hbg, hi, ?_⟩
    rw [card_insert_of_not_mem heb]
    omega

end XuGap.Sprint05

#print axioms XuGap.Sprint05.degree_identity
#print axioms XuGap.Sprint05.tight_partition
#print axioms XuGap.Sprint05.extend_primitive
#print axioms XuGap.Sprint05.complete_primitive
