import XuGap.WardImbalanceMean
import XuGap.WardImbalanceWitness
import XuGap.WardImbalanceRotate

/-!
# An atom of mass larger than one over the window length gives a phase witness
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem detect {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (t : ℝ) {a : ℤ}
    (hp : (n:ℝ)^2*q+n < (n:ℝ)^2 * atom r m a) :
    ∃ i ∈ Finset.range n, ∃ j ∈ Finset.range n,
      i ≠ j ∧ q < project r m (tone t i j) a := by
  apply frequency hq (fun i j => project r m (tone t i j) a)
  · intro i
    simp only [tone,sub_self,zero_mul,project_zero r m hm]
  exact lt_of_lt_of_le hp (mean_spot r m hm n t a)

theorem detect_rate {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q)
    (t : ℝ) {a : ℤ} (hp : q+1/(n:ℝ) < atom r m a) :
    ∃ i ∈ Finset.range n, ∃ j ∈ Finset.range n,
      i ≠ j ∧ q < project r m (tone t i j) a := by
  apply detect r m hm hq t
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)^2*(q+1/(n:ℝ)) = (n:ℝ)^2*q+n := by
    field_simp
    ring
  rw [← he]
  exact mul_lt_mul_of_pos_left hp (sq_pos_of_pos h)

#print axioms XuGap.WardImbalance.detect
#print axioms XuGap.WardImbalance.detect_rate

end XuGap.WardImbalance
