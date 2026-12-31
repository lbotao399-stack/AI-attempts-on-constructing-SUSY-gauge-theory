import SeaDisk.Later
import SeaDisk.GlobalBound

/-! A deterministic test list of exclusively even orders. Its cardinality is logarithmic in the number of pairs. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def testOrder (n k : ℕ) := min (pairCount n) (2^(k+1))

theorem test_even (n k : ℕ) : Even (testOrder n k) := by
  unfold testOrder
  rcases min_choice (pairCount n) (2^(k+1)) with h|h
  · rw [h,pairCount]
    exact even_two.mul_left _
  · rw [h,pow_succ]
    exact even_two.mul_left _

omit [NeZero n] in
theorem test_window (p : 0 < j) (h : j ≤ pairCount n) :
    j.log2 ≤ (pairCount n).log2 ∧ j ≤ testOrder n j.log2 ∧ testOrder n j.log2 ≤ 2*j := by
  have a := Nat.log2_self_le p.ne'
  have b := (Nat.log2_lt p.ne').mp (Nat.lt_succ_self j.log2)
  exact ⟨(Nat.le_log2 (p.trans_le h).ne').mpr (a.trans h),le_min h b.le,
    (min_le_right _ _).trans (by rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]; exact a)⟩

def Dyadic (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ N in atTop, ∀ k ≤ (pairCount (tr.size i N)).log2,
    let d := testOrder (tr.size i N) k
    (amplitude (tr.size i N) (tr.β i N) d).re ≤ (d.factorial:ℝ) * (scale tr N ^ b)^d

#print axioms SeaDisk.testOrder
#print axioms SeaDisk.test_even
#print axioms SeaDisk.test_window
#print axioms SeaDisk.Dyadic

end SeaDisk
end
