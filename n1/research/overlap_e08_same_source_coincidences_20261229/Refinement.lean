import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

variable {ι E : Type*} [AddCommGroup E]

/-- Descend just on the failed part. Each alternative carries a whole
    jointly tested coefficient, so this recursion also partitions its jets. -/
def stop (S : Finset ι) (child : ι → ι → ι)
    (clean : ℕ → ι → Prop) [∀ n, DecidablePred (clean n)] (v : ι → E) :
    ℕ → ι → E
  | 0, i => v i
  | n + 1, i => if clean n i then v i
      else ∑ k ∈ S, stop S child clean v n (child i k)

/-- Exact selection works for any tree of tests preserving the value
    on the union, including overlapping partitions of unity. -/
theorem stop_eq (S : Finset ι) (child : ι → ι → ι)
    (clean : ℕ → ι → Prop) [∀ n, DecidablePred (clean n)] (v : ι → E)
    (split : ∀ i, ∑ k ∈ S, v (child i k) = v i) (n : ℕ) (i : ι) :
    stop S child clean v n i = v i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [stop]
    split
    · rfl
    · simpa only [ih] using split i

/-- Mixed jet of a label through two derivatives. -/
def jet2 (p q r : ι → ℝ) (u v w : ℝ) (k : ι) : ℝ :=
  p k * w + 2 * q k * v + r k * u

theorem patch_jets (S : Finset ι) (p q r : ι → ℝ) (u v w : ℝ)
    (hp : ∑ k ∈ S, p k = 1) (hq : ∑ k ∈ S, q k = 0)
    (hr : ∑ k ∈ S, r k = 0) :
    ∑ k ∈ S, jet2 p q r u v w k = w := by
  unfold jet2
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
      ← mul_sum, hp, hq, hr]
  ring

/-- Apply an additive reading *after* localizing the joint input. -/
theorem before_reading {F : Type*} [AddCommGroup F] (S : Finset ι)
    (P : ι → E) (v : E) (split : ∑ i ∈ S, P i = v) (r : E →+ F) :
    ∑ i ∈ S, r (P i) = r v := by rw [← map_sum, split]

/-- Scalar in the exponent on a multiple coefficient. -/
theorem scalar_balance [DecidableEq ι] (early late : Finset ι) (w loc : ι → E)
    (change : E) (sep : Disjoint early late) :
    (∑ i ∈ early, w i) - (∑ i ∈ early ∪ late, loc i) + change =
      (∑ i ∈ early, (w i - loc i)) - (∑ i ∈ late, loc i) + change := by
  classical
  rw [sum_union sep, sum_sub_distrib]
  abel

/-- A scalar centered against the full vacuum. Its short history
    cancels even on an intermediate cut. -/
theorem centered_leaf (fine coarser mean : E) (h : mean = fine + coarser) :
    fine - mean = -coarser := by rw [h]; abel

#print axioms Overlap.CoincidentSource.stop
#print axioms Overlap.CoincidentSource.stop_eq
#print axioms Overlap.CoincidentSource.jet2
#print axioms Overlap.CoincidentSource.patch_jets
#print axioms Overlap.CoincidentSource.before_reading
#print axioms Overlap.CoincidentSource.scalar_balance
#print axioms Overlap.CoincidentSource.centered_leaf

end Overlap.CoincidentSource
