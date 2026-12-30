import OrderedMass.Polynomial
import LatticeGap.Root

/-! The same real and complex mass coordinates for a word and the empty insertion. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]

def partition (n : ℕ) [NeZero n] (β b : ℝ) : ℂ[X] :=
  extend β b (jet_one (n := n))

theorem partition_real (β b t : ℝ) :
    (partition n β b).eval (t : ℂ) = denominator (n := n) β (t*b) := by
  simp only [partition, extend_real, numerator, integral, Pi.one_apply, berezin_one, denominator]

theorem expect_real (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) (t : ℝ) :
    (extend β b h).eval (t : ℂ) / (partition n β b).eval (t : ℂ) =
      expect β (t*b) (A t) := by
  rw [extend_real, partition_real]
  rfl

theorem partition_zero (β b : ℝ) :
    (partition n β b).eval 0 = denominator (n := n) β 0 := by
  simpa using partition_real (n := n) β b 0

theorem expect_zero (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) :
    (extend β b h).eval 0 / (partition n β b).eval 0 = expect β 0 (A 0) := by
  simpa using expect_real β b h 0

theorem expect_one (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) :
    (extend β b h).eval 1 / (partition n β b).eval 1 = expect β b (A 1) := by
  simpa using expect_real β b h 1

#print axioms OrderedMass.partition
#print axioms OrderedMass.partition_real
#print axioms OrderedMass.expect_real
#print axioms OrderedMass.partition_zero
#print axioms OrderedMass.expect_zero
#print axioms OrderedMass.expect_one

end OrderedMass
end
