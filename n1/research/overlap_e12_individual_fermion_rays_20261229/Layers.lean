import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
A marked layer is shielded if it occurs in the middle block of
2L+1 consecutive blocks, all with precisely the same alphabet.
The start and end of the interval are allowed to vary. Empty layers
carry no mark. No dependence on the path length is permitted.
-/

variable {α : Type*}

def contained (W : ℕ → Finset α) (s : Finset α) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → W i ⊆ s

def covers (W : ℕ → Finset α) (s : Finset α) (a b : ℕ) : Prop :=
  ∀ p ∈ s, ∃ i, a ≤ i ∧ i < b ∧ p ∈ W i

def exposed (W : ℕ → Finset α) (L j : ℕ) : Prop :=
  (W j).Nonempty ∧
  ∀ (s : Finset α) (g : ℕ → ℕ), StrictMono g →
    contained W s (g 0) (g (2*L+1)) →
    (∀ k < 2*L+1, covers W s (g k) (g (k+1))) →
    g L ≤ j → j < g (L+1) → False

/-- A sequence of (2L+1)^r distinct active layers in an alphabet
of size at most r cannot consist only of exposed layers. -/
theorem layer_bound (W : ℕ → Finset α) (L r : ℕ) (s : Finset α) (f : ℕ → ℕ)
    (hf : StrictMono f) (rank : s.card ≤ r)
    (allIn : contained W s (f 0) (f ((2*L+1)^r)))
    (bad : ∀ i < (2*L+1)^r, exposed W L (f i)) : False := by
  classical
  induction r generalizing s f with
  | zero =>
    obtain ⟨p, hp⟩ := (bad 0 (by simp)).1
    have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have h := allIn (f 0) le_rfl (hf (by simp)) hp
    simp [hs] at h
  | succ r ih =>
    let n := (2*L+1)^r
    have pos : 0 < n := by unfold n; positivity
    let g : ℕ → ℕ := fun k ↦ f (k*n)
    have hm : StrictMono g := fun _ _ h ↦ hf (Nat.mul_lt_mul_of_pos_right h pos)
    have eq : (2*L+1)^(r+1) = (2*L+1)*n := by rw [pow_succ']
    rw [eq] at bad allIn
    have mid : L*n < (2*L+1)*n := Nat.mul_lt_mul_of_pos_right (by omega) pos
    apply (bad _ mid).2 s g hm _ _ le_rfl (hm (Nat.lt_succ_self L))
    · simpa only [g, zero_mul] using allIn
    intro k hk p hp
    refine Classical.byContradiction ?_
    intro hmiss
    let u : ℕ → ℕ := fun i ↦ f (k*n+i)
    have um : StrictMono u := fun _ _ h ↦ hf (Nat.add_lt_add_left h _)
    have last : k*n+n ≤ (2*L+1)*n := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hk
    have small := Finset.card_erase_add_one hp
    apply ih (s.erase p) u um (by omega)
    · intro i hi hj q hq
      refine Finset.mem_erase.mpr ⟨?_, allIn i
        ((hf.monotone (Nat.zero_le _)).trans hi) (hj.trans_le (hf.monotone last)) hq⟩
      rintro rfl
      apply hmiss
      refine ⟨i, ?_, ?_, hq⟩
      · simpa only [u, Nat.add_zero, g] using hi
      · change i < f ((k+1)*n)
        rw [Nat.succ_mul k n]
        exact hj
    intro i hi
    exact bad _ (lt_of_lt_of_le (Nat.add_lt_add_left hi (k*n)) last)

#print axioms Overlap.Rays.contained
#print axioms Overlap.Rays.covers
#print axioms Overlap.Rays.exposed
#print axioms Overlap.Rays.layer_bound

end Overlap.Rays
