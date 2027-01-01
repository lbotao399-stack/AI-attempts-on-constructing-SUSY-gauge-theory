import ExactContacts.Programme
import NativeWindow.Programme

/-!
# Contact at every index, before taking either limit

The two exact identities include the actual tied scalar of the
massive branch. Arbitrary derivative tests and coincident insertions
are allowed here. The later mass comparison is a separate estimate.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.OneMap
open LatticeDag.BoundsSplit LatticeDag.Ordered NativeWindow
namespace ExactContacts

variable {tr : Trajectory}

theorem every_test {R R' : Renormalization tr} {z z' : NativeDelay.Scalar}
    (h : ∀ i N w, wordVal R z i N w = wordO R' z' i N w) (G : Set Label) (d i : ℕ) :
    BridgeAt G R z R' z' (fun _ _ _ => 0) d i := by
  intro A n δ M η _ _ _ e
  refine Eventually.of_forall fun N w _ => ?_
  rw [h,sub_self,norm_zero]
  exact e.le

namespace Seed
variable (s : Seed tr) (l : Selection (ordinary s.ordered) → Mixture) (r : ℕ)

theorem mass_words (i N : ℕ) (w : BoundsSplit.Word) :
    wordVal (s.programme l).R (tiedScalar (s.programme l).R (s.notes r)) i N w =
      wordO (s.fields l r).R (s.fields l r).z i N w :=
  exact_ordinary s.ordered _ s.local_field i N w

theorem zero_words (i N : ℕ) (w : BoundsSplit.Word) :
    wordVal (s.notes r).R (s.notes r).z i N w =
      wordO (atZero (s.fields l r).R0) (s.fields l r).z0 i N w :=
  exact_ordinary (atZero s.ordered0) (s.notes r).z s.local0 i N w

theorem tests (d i : ℕ) :
    massiveAt (s.notes r) (s.fields l r) (fun _ _ _ => 0) d i ∧
      zeroAt (s.notes r) (s.fields l r) (fun _ _ _ => 0) d i :=
  ⟨every_test (s.mass_words l r) _ d i,every_test (s.zero_words l r) _ d i⟩

theorem both : Ordered.Contact (s.notes r) (s.fields l r) := by
  constructor
  · refine ⟨fun _ _ => 0,Eventually.of_forall fun i _ _ _ _ _ _ _ u => ?_⟩
    exact Eventually.of_forall fun N w _ => by rw [s.mass_words,sub_self,norm_zero]; exact u.le
  refine ⟨fun _ => 0,Eventually.of_forall fun i _ _ _ _ _ _ _ u => ?_⟩
  exact Eventually.of_forall fun N w _ => by rw [s.zero_words,sub_self,norm_zero]; exact u.le

end Seed
end ExactContacts
