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
Backward slicing of a tensor. Prefixes are stored in reverse
order. The set of allowed coordinates at each step may depend
on every earlier choice, including the earlier spatial cells.
-/

variable {ι : Type*}

def traceTree (allowed : List ι → Finset ι) (w : List ι → ℝ) : ℕ → List ι → ℝ
  | 0, xs => w xs
  | n+1, xs => ∑ i ∈ allowed xs, traceTree allowed w n (i :: xs)

theorem sliced_trace (free allowed : List ι → Finset ι) (w : List ι → ℝ)
    (E : ℝ) (n : ℕ) (xs : List ι) (pos : 0 ≤ E)
    (step : ∀ (ys : List ι) (r : ℕ), xs.length ≤ ys.length →
      ys.length + r + 1 = xs.length + n →
      E * traceTree free w (r+1) ys ≤
        ∑ i ∈ allowed ys, traceTree free w r (i :: ys)) :
    E ^ n * traceTree free w n xs ≤ traceTree allowed w n xs := by
  induction n generalizing xs with
  | zero => simp [traceTree]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (step xs n le_rfl (by omega))
      (pow_nonneg pos n)).trans ?_
    rw [Finset.mul_sum, traceTree]
    refine Finset.sum_le_sum ?_
    intro i _
    refine ih (i :: xs) ?_
    intro ys r hl he
    apply step ys r
    · simp only [List.length_cons] at hl
      omega
    · simp only [List.length_cons] at he
      omega

theorem norm_from_slices (free allowed : List ι → Finset ι) (w : List ι → ℝ)
    (ν T R : ℝ) (n : ℕ) (hR : 0 ≤ R)
    (total : T ^ 2 = traceTree free w n [])
    (sep : traceTree allowed w n [] ≤ R ^ 2)
    (step : ∀ (ys : List ι) (r : ℕ), ys.length + r + 1 = n →
      ν ^ 2 * traceTree free w (r+1) ys ≤
        ∑ i ∈ allowed ys, traceTree free w r (i :: ys)) :
    ν ^ n * T ≤ R := by
  have h := (sliced_trace free allowed w (ν ^ 2) n [] (sq_nonneg _) (by
    intro ys r _ he
    apply step ys r
    simpa using he)).trans sep
  rw [← total, pow_right_comm, ← mul_pow] at h
  by_contra! hh
  nlinarith

#print axioms Overlap.Moments.traceTree
#print axioms Overlap.Moments.sliced_trace
#print axioms Overlap.Moments.norm_from_slices

end Overlap.Moments
