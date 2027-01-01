import ExactContacts.Hereditary
import ExactContacts.Thirteen

/-!
# Both contact directions, on all labels with an arbitrary prescribed scalar

The same `N` works for all products with factors in a filtration level.
The restriction is on the weight of each individual insertion.
No part of the proof bounds the number of insertions or their total weight.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit
  SectorGap.LocalOrder
namespace ExactContacts

variable {tr : Trajectory} {R : Renormalization tr}
  (z : ℕ → ℕ → Label → Test → ℂ)

theorem retained_words (h : chosen R = R) {i N k : ℕ} (u : k < 6 + 2*tr.size i N)
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim k) :
    wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w :=
  at_word_of_local R z i N w fun p hp =>
    retained_local R ((chosen_fixed R).mp h i N p.1) (hw p hp) u

theorem retained_forward (h : chosen R = R) {i N k : ℕ} (u : k < 6 + 2*tr.size i N)
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim k) :
    wordVal R z i N w = wordO (Wick.transform R) (orderedScalar R z) i N w := by
  simpa only [ordinary_transform,plain_ordered] using
    retained_words (orderedScalar R z) (choose_transform h) u w hw

theorem eventually_local (h : chosen R = R) (i : ℕ) (F : Finset Label) :
    ∀ᶠ N in atTop, ∀ V ∈ F, LocalAgreement R i N V := by
  refine (eventually_all_finset F).mpr fun V _ => ?_
  obtain ⟨k,b⟩ := OneMap.exists_dim V
  filter_upwards [(tr.sites_unbounded i).eventually_ge_atTop k] with N u
  have a : k ≤ tr.size i N := by exact_mod_cast u
  exact retained_local R ((chosen_fixed R).mp h i N V) b (by omega)

theorem eventually_equal (h : chosen R = R) (i : ℕ) (F : Finset Label) :
    ∀ᶠ N in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ F) →
      wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w :=
  (eventually_local h i F).mono fun N a w b =>
    at_word_of_local R z i N w fun p hp => a p.1 (b p hp)

theorem contact_all (h : chosen R = R) (G : Set Label) :
    ContactIsLower G (ordinary R) (plainScalar R z) R z := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i F _ _ _ _ _ _ he => ?_⟩
  refine (eventually_equal z h i F).mono fun N b w hw => ?_
  rw [b w hw.label,sub_self,norm_zero]
  exact he.le

theorem contact_all_forward (h : chosen R = R) (G : Set Label) :
    ContactIsLower G R z (Wick.transform R) (orderedScalar R z) := by
  simpa only [ordinary_transform,plain_ordered] using
    contact_all (orderedScalar R z) (choose_transform h) G

theorem exact_pair (R : Renormalization tr) (G : Set Label) :
    ContactIsLowerN G (ordinary (chosen R)) (plainScalar (chosen R) z) (chosen R) z ∧
    ContactIsLowerN G (chosen R) z (Wick.transform (chosen R)) (orderedScalar (chosen R) z) :=
  ⟨(contact_all z (chosen_twice R) G).bounded,
    (contact_all_forward z (chosen_twice R) G).bounded⟩

end ExactContacts
