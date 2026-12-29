import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
Block compression without paying the number of blocks. A vector of E
can stack all the images of one trial R-frame. One common choice of
block signs preserves the Gram matrix of that frame in the domain.
Treat complex Hilbert spaces by restriction of scalars.
-/

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sign_step (x y : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 ∨ ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖-x + y‖ ^ 2 := by
  rw [add_comm (-x), ← sub_eq_add_neg, norm_sub_rev]
  have h := parallelogram_law_with_norm ℝ x y
  by_contra! he
  nlinarith [he.1, he.2]

theorem sign_witness (s : Finset ι) (v : ι → E) :
    ∃ ε : ι → Bool, ∑ i ∈ s, ‖v i‖ ^ 2 ≤
        ‖∑ i ∈ s, (if ε i then v i else -v i)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ false, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε⟩ := ih
    let S := ∑ i ∈ s, (if ε i then v i else -v i)
    have same (b : Bool) :
        ∑ i ∈ s, (if (Function.update ε a b) i then v i else -v i) = S := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have ine : i ≠ a := by rintro rfl; contradiction
      simp only [Function.update_of_ne ine]
    rcases sign_step (v a) S with hp | hn
    · refine ⟨Function.update ε a true, ?_⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha, same, Function.update_self, if_pos rfl]
      exact le_trans (add_le_add_left hε _) hp
    · refine ⟨Function.update ε a false, ?_⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha, same, Function.update_self, if_neg (by decide)]
      exact le_trans (add_le_add_left hε _) hn

theorem energy_of_signs (s : Finset ι) (v : ι → E) (K : ℝ)
    (test : ∀ ε : ι → Bool, ‖∑ i ∈ s, (if ε i then v i else -v i)‖ ^ 2 ≤ K ^ 2) :
    ∑ i ∈ s, ‖v i‖ ^ 2 ≤ K ^ 2 := by
  obtain ⟨ε, hε⟩ := sign_witness s v
  exact hε.trans (test ε)

theorem near_compression (s : Finset ι) (v : ι → E) (near : ι → ℝ) (ν K : ℝ)
    (hν : ν ^ 2 ≤ 1)
    (escape : ∀ i ∈ s, near i ^ 2 ≤ (1 - ν ^ 2) * ‖v i‖ ^ 2)
    (test : ∀ ε : ι → Bool, ‖∑ i ∈ s, (if ε i then v i else -v i)‖ ^ 2 ≤ K ^ 2) :
    ∑ i ∈ s, near i ^ 2 ≤ (1 - ν ^ 2) * K ^ 2 := by
  refine (Finset.sum_le_sum escape).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (energy_of_signs s v K test) (sub_nonneg.mpr hν)

#print axioms Overlap.Moments.sign_step
#print axioms Overlap.Moments.sign_witness
#print axioms Overlap.Moments.energy_of_signs
#print axioms Overlap.Moments.near_compression

end Overlap.Moments
