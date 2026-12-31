import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace WordTaggedWick

/-- A diagonal block Wick covariance pulled back by a sum of word-tagged
fields gives the sum of the original covariance contributions. -/
theorem diagonal_pullback {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (I : Finset ι) (c K S : ι → R)
    (h : ∀ i ∈ I, c i * c i * K i = S i) :
    (∑ i ∈ I, ∑ j ∈ I, if i=j then c i*c j*K i else 0) =
       ∑ i ∈ I, S i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simpa using h i hi
  · intro j hj hji
    simp [Ne.symm hji]
  · intro hnot
    exact False.elim (hnot hi)

/-- Marking one substituted internal leg is paid by the spare input
field radius, uniformly in the original monomial degree. -/
theorem marked_leg_reserve (A H : ℝ) (hA : 0 ≤ A) (hH : A ≤ H) (p : ℕ) :
    (p:ℝ) * A^(p-1) * (H-A) ≤ H^p := by
  cases p with
  | zero => simp
  | succ p =>
    have hD : 0 ≤ H-A := sub_nonneg.mpr hH
    have h : A+(H-A)=H := by ring
    calc
      _ = A^p * (H-A)^(p+1-p) * ((p+1).choose p : ℝ) := by
        simp
        ring
      _ ≤ (A+(H-A))^(p+1) := by
        rw [add_pow]
        exact Finset.single_le_sum (f := fun m : ℕ => A^m * (H-A)^(p+1-m) * ((p+1).choose m : ℝ)) (fun n hn => by positivity) (by simp)
      _ = H^(p+1) := by rw [h]


/-- Any same-tag contraction joins the two literal gauge-read supports. -/
theorem shared_word_overlap {σ : Type*} [DecidableEq σ]
    (Y X Z : Finset σ) (hY : Y.Nonempty) (hX : Y⊆X) (hZ : Y⊆Z) :
    (X∩Z).Nonempty := by
  obtain ⟨x,hx⟩ := hY
  exact ⟨x,Finset.mem_inter.mpr ⟨hX hx,hZ hx⟩⟩

#print axioms diagonal_pullback
#print axioms marked_leg_reserve
#print axioms shared_word_overlap
end WordTaggedWick
