import ExactContacts.Local

/-!
# From ordered to ordinary, with the prescribed scalar

One cutoff serves all words in the given alphabet, without any
support, separation, order or seminorm restriction on the tests.
No comparison of denominators is used.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit
  SectorGap.LocalOrder LatticeOpen
namespace ExactContacts

variable {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ)

def plainScalar (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  z i N V f - num tr i N (unitJet R i N V) f

theorem num_sub (tr : Trajectory) (i N : ℕ) (k t : List (Fin 4) →₀ ℂ) (f : Test) :
    num tr i N (k - t) f = num tr i N k f - num tr i N t f := by
  have add (a b : List (Fin 4) →₀ ℂ) :
      num tr i N (a+b) f = num tr i N a f + num tr i N b f := by
    simp only [num,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    exact congrArg _ (Finsupp.sum_add_index' (by simp) (by intros; rw [mul_add]))
  exact sub_eq_iff_eq_add.mpr (by rw [← add,sub_add_cancel]) |>.symm

theorem scalar_coefficients (k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ)
    (a : ∀ i N V f, z i N V f = num tr i N (k i N V) f) (i N : ℕ) (V : Label) (f : Test) :
    plainScalar R z i N V f = num tr i N (k i N V - unitJet R i N V) f := by
  rw [plainScalar,a,num_sub]

theorem at_word_of_local (i N : ℕ) (w : Word)
    (e : ∀ p ∈ w, LocalAgreement R i N p.1) :
    wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w := by
  unfold wordVal wordO
  apply congrArg
  funext U
  unfold wordObs
  congr 1
  exact List.map_congr_left fun p hp => subtracted_of_local R p.2 U (e p hp) _

theorem at_word (i N : ℕ) (w : Word)
    (e : ∀ p ∈ w, ∀ γ, R.ren i N p.1 γ ∈ Wick.allowedSpace (tr.size i N)) :
    wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w :=
  at_word_of_local R z i N w fun p hp => allowed_local R (e p hp)

theorem all_words {G : Set Label} (s : Wick.Support R G) (i : ℕ)
    (F : Finset Label) (g : ∀ V ∈ F, V ∈ G) :
    ∀ᶠ N in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ F) →
      wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w := by
  have a : ∀ᶠ N in atTop, ∀ V ∈ F, ∀ γ, R.ren i N V γ ∈ Wick.allowedSpace (tr.size i N) :=
    (eventually_all_finset F).mpr fun V h => Wick.allowed_at R G s i V (g V h)
  exact a.mono fun N b w h => at_word R z i N w fun p hp => b p.1 (h p hp)

theorem inverse_contact {G : Set Label} (s : Wick.Support R G) :
    ContactIsLower G (ordinary R) (plainScalar R z) R z := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i F _ _ _ _ g _ he => ?_⟩
  refine (all_words R z s i F g).mono fun N b w h => ?_
  rw [b w h.label,sub_self,norm_zero]
  exact he.le

theorem inverse_bounded {G : Set Label} (s : Wick.Support R G) :
    ContactIsLowerN G (ordinary R) (plainScalar R z) R z :=
  (inverse_contact R z s).bounded

theorem whole_level {i N k : ℕ} (h : k < tr.size i N)
    (s : ∀ V ∈ Label.dim k, ∀ γ, R.ren i N V γ ∈ Wick.groupedSpace)
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim k) :
    wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w :=
  at_word R z i N w fun p hp γ => Wick.allowed_fine (s p.1 (hw p hp) γ)
    (R.ren_dim i N k p.1 (hw p hp) γ).1 (lt_of_le_of_lt (Nat.sub_le _ _) h)

end ExactContacts
