import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Finset
open scoped ComplexConjugate

variable {ι κ : Type*}

/-- Per-profile quadratic evaluation. The profile factors are included
in M before choosing the computational basis for its trace. -/
def read (I : Finset ι) (M : ι → ι → ℂ) (u : ι → ℂ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ I, M i j * (u i * conj (u j))

theorem trace_change [DecidableEq ι] (I : Finset ι) (S : Finset κ)
    (M : ι → ι → ℂ) (U : κ → ι → ℂ)
    (unitary : ∀ i ∈ I, ∀ j ∈ I,
      (∑ k ∈ S, U k i * conj (U k j)) = if i=j then 1 else 0) :
    (∑ k ∈ S, read I M (U k)) = ∑ i ∈ I, M i i := by
  unfold read
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ j ∈ I, M i j * (if i=j then 1 else 0) := by
      refine sum_congr rfl ?_
      intro j hj
      rw [← mul_sum,unitary i hi j hj]
    _ = _ := by simp [mul_ite,hi]

/-- Only basis vectors on which the profile can see the selected
subspace are needed. The ambient number of columns disappears. -/
theorem range_only [DecidableEq ι] (I : Finset ι) (S T : Finset κ)
    (sub : T ⊆ S) (M : ι → ι → ℂ) (U : κ → ι → ℂ)
    (unitary : ∀ i ∈ I, ∀ j ∈ I,
      (∑ k ∈ S, U k i * conj (U k j)) = if i=j then 1 else 0)
    (invisible : ∀ k ∈ S, k ∉ T → read I M (U k) = 0) :
    (∑ i ∈ I, M i i) = ∑ k ∈ T, read I M (U k) := by
  rw [← trace_change I S M U unitary]
  exact (sum_subset sub invisible).symm

/-- In a different, unprojected, positive reading the same selected
vectors may always be charged to the full profile trace. -/
theorem pay_full [DecidableEq ι] (I : Finset ι) (S : Finset κ)
    (M : ι → ι → ℂ) (U : κ → ι → ℂ)
    (unitary : ∀ i ∈ I, ∀ j ∈ I,
      (∑ k ∈ S, U k i * conj (U k j)) = if i=j then 1 else 0)
    (pos : ∀ k ∈ S, 0 ≤ (read I M (U k)).re)
    (k : κ) (hk : k ∈ S) :
    (read I M (U k)).re ≤ (∑ i ∈ I, M i i).re := by
  rw [← trace_change I S M U unitary, Complex.re_sum]
  exact single_le_sum pos hk

theorem rank_price (s : Finset ι) (D : ℕ) (f : ι → ℝ) (B : ℝ)
    (small : s.card ≤ D) (bp : 0 ≤ B)
    (price : ∀ i ∈ s, f i ≤ B) : ∑ i ∈ s, f i ≤ D * B := by
  calc
    _ ≤ ∑ _i ∈ s, B := sum_le_sum price
    _ = (s.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast small) bp

#print axioms Overlap.Trace.read
#print axioms Overlap.Trace.trace_change
#print axioms Overlap.Trace.range_only
#print axioms Overlap.Trace.pay_full
#print axioms Overlap.Trace.rank_price

end Overlap.Trace
