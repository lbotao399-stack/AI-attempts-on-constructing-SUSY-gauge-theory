import ExactContacts.Short
import ExactContacts.Bridge

/-! # No condition on a renormalization in engineering dimension at most 13/2 -/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit
open SectorGap.LocalOrder LatticeOpen
namespace ExactContacts

variable {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ)

theorem short_local {i N : ℕ} (h : 4 ≤ tr.size i N)
    {V : Label} (b : V ∈ Label.dim 13) : LocalAgreement R i N V :=
  fun U x γ => short_site h (tr.lattice i N).even (tr.a_pos N) U x (Nat.sub_le _ _)
    (R.ren_dim i N 13 V b γ).1

theorem short_words {i N : ℕ} (h : 4 ≤ tr.size i N)
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim 13) :
    wordVal (ordinary R) (plainScalar R z) i N w = wordO R z i N w :=
  at_word_of_local R z i N w fun p hp => short_local R h (hw p hp)

theorem contact_thirteen :
    ContactIsLower (Label.dim 13 : Set Label) (ordinary R) (plainScalar R z) R z := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i F _ _ _ _ g _ he => ?_⟩
  filter_upwards [(tr.sites_unbounded i).eventually_ge_atTop 4] with N u w e
  have h : 4 ≤ tr.size i N := by exact_mod_cast u
  rw [short_words R z h w (fun p hp => g _ (e.label p hp)),sub_self,norm_zero]
  exact he.le

def orderedScalar (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  z i N V f + num tr i N (unitJet (Wick.transform R) i N V) f

theorem plain_ordered : plainScalar (Wick.transform R) (orderedScalar R z) = z := by
  funext i N V f
  rw [plainScalar,orderedScalar,add_sub_cancel_right]

theorem ordered_plain : orderedScalar (ordinary R) (plainScalar R z) = z := by
  funext i N V f
  rw [orderedScalar,transform_ordinary,plainScalar,sub_add_cancel]

theorem forward_thirteen :
    ContactIsLower (Label.dim 13 : Set Label) R z (Wick.transform R) (orderedScalar R z) := by
  simpa only [ordinary_transform,plain_ordered] using
    contact_thirteen (Wick.transform R) (orderedScalar R z)

theorem forward_words {i N : ℕ} (h : 4 ≤ tr.size i N)
    (w : Word) (hw : ∀ p ∈ w, p.1 ∈ Label.dim 13) :
    wordVal R z i N w = wordO (Wick.transform R) (orderedScalar R z) i N w := by
  simpa only [ordinary_transform,plain_ordered] using
    short_words (Wick.transform R) (orderedScalar R z) h w hw

end ExactContacts
