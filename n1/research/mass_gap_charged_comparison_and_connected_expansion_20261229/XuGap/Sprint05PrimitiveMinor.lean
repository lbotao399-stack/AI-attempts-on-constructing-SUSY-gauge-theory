import XuGap.Sprint05Packing
import XuGap.Sprint05MaskedMinor

/-!
The exact signed primitive restriction after extracting a full sparse partial matching.
Only the slot parity of the augmented graph is used about its completions.
-/
open Finset Equiv
open scoped Classical

namespace XuGap.Sprint05

variable {V E I R : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  [Fintype I] [DecidableEq I] [CommRing R]

def augmentedCount (u v : E → V) (F : Finset E) (a b : V) (x y : I → V)
    (σ : Perm I) (c : V → Bool) : ℕ :=
  (boundary u v F c).card + (if c a = c b then 0 else 1) +
    (univ.filter fun j => c (x (σ j)) ≠ c (y j)).card

def Pass (u v : E → V) (F : Finset E) (a b : V) (x y : I → V) (σ : Perm I) : Prop :=
  ∀ c : V → Bool, c a = false → (∃ z, c z = true) →
    4 ≤ augmentedCount u v F a b x y σ c

theorem primitive_minor {u v : E → V} {F : Finset E} (a b : V) (x y : I → V)
    (h : Sparse u v F) (he : F.card + 2 = 2 * Fintype.card V)
    (hp : ∀ σ c, augmentedCount u v F a b x y σ c % 2 = 0) :
    ∃ C : Finset (V → Bool), C.card + 1 ≤ Fintype.card V ∧
      ∀ M : Matrix I I R,
        (∑ D ∈ C.powerset, (-1 : R)^D.card * (maskedMinor M x y D).det) =
        ∑ σ : Perm I, if Pass u v F a b x y σ
          then ((Perm.sign σ : ℤ) : R) * ∏ j : I, M (σ j) j else 0 := by
  obtain ⟨T,U,hTU,hd,ht,hu,hn,_⟩ := pack_tight a h he
  let C := univ.filter (critical u v a T U a b)
  have hmem (c : V → Bool) : c ∈ C ↔ critical u v a T U a b c := by simp [C]
  have hc := critical_count (U := U) (a := a) (b := b) ht C (fun c hm => (hmem c).mp hm)
  refine ⟨C, by omega, fun M => ?_⟩
  rw [residual_determinant]
  refine sum_congr rfl fun σ _ => ?_
  let m := fun c : V → Bool => (univ.filter fun j => c (x (σ j)) ≠ c (y j)).card
  have hk (c : V → Bool) : augmentedCount u v F a b x y σ c =
      (boundary u v T c).card + (boundary u v U c).card +
      (if c a = c b then 0 else 1) + m c := by
    have hdis : Disjoint (boundary u v T c) (boundary u v U c) :=
      hd.mono (filter_subset _ _) (filter_subset _ _)
    have hbd : boundary u v F c = boundary u v T c ∪ boundary u v U c := by
      rw [← hTU]
      exact filter_union _ _ _
    rw [augmentedCount, hbd, card_union_of_disjoint hdis]
  have hp' : Pass u v F a b x y σ ↔ ∀ c ∈ C, ∃ j, c (x (σ j)) ≠ c (y j) := by
    unfold Pass
    rw [exact_cut_test ht hu a b m _ hk (hp σ)]
    simp only [hmem, m, card_pos, filter_nonempty_iff, mem_univ, true_and]
  by_cases hh : Pass u v F a b x y σ
  · rw [if_pos hh, prod_eq_one (fun c hc' => if_pos (hp'.mp hh c hc')), mul_one]
  · rw [if_neg hh]
    have hn' := mt hp'.mpr hh
    push_neg at hn'
    obtain ⟨c, hcm, hnone⟩ := hn'
    have hno : ¬∃ j, c (x (σ j)) ≠ c (y j) := by simp [hnone]
    rw [prod_eq_zero hcm (if_neg hno), mul_zero]

end XuGap.Sprint05

#print axioms XuGap.Sprint05.primitive_minor
