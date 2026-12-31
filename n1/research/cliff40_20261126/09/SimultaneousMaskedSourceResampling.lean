import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace SimultaneousMaskedSourceResampling

/-- A finite partition into two held gates, not an assertion that
the separate conditioned gates can read each other's active variables. -/
theorem gate_partition {R : Type*} [CommRing R] (a g h : R) :
    a * (g*h + g*(1-h) + (1-g)*h + (1-g)*(1-h)) = a := by ring

/-- Conditional product repair: if the two-replica mixed terms factor
into same-held conditional means, the difference product gives twice
the missing covariance. -/
theorem replica_covariance {R : Type*} [CommRing R] (fr f r : R) :
    fr - f*r + fr - f*r = 2*(fr-f*r) := by ring

/-- The deterministic reference shift changes a singleton but not
the corresponding covariance. -/
theorem shift_covariance {R : Type*} [CommRing R] (fg f g c d : R) :
    (fg-c*g-d*f+c*d) - (f-c)*(g-d) = fg-f*g := by ring

/-- Exact three-occurrence product correction using cumulant partitions:
the terms not containing a marked singleton retain every other contact. -/
theorem three_marked_correction {R : Type*} [CommRing R]
    (a b c ab ac bc abc : R) :
    (abc + ab*c + ac*b + bc*a + a*b*c) - a*(bc+b*c)
      = abc + ab*c + ac*b := by ring

/-- Finite selected pad cardinal upper bound; overlap never increases
the total number of active cells. -/
theorem union_card {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (A : ι → Finset α) (v : ℕ) (h : ∀ i∈S,(A i).card≤v) :
    (S.biUnion A).card ≤ S.card*v := by
  calc
    (S.biUnion A).card ≤ ∑ i ∈ S, (A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, v := Finset.sum_le_sum h
    _ = S.card*v := by simp

/-- Geometric attachment receipt: a very small scalar-tail price
cannot increase a fixed positive source envelope by more than a
factor two under the half-gate. -/
theorem half_gate (a t : ℝ) (ha : 0≤a) (_ht : 0≤t) (h : t≤1/2) :
    a/(1-t) ≤ 2*a := by
  have hp : 0 < 1-t := by linarith
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

#print axioms gate_partition
#print axioms replica_covariance
#print axioms shift_covariance
#print axioms three_marked_correction
#print axioms union_card
#print axioms half_gate
end SimultaneousMaskedSourceResampling
