import OddVacuum.Rank
import SeaDisk.NullRank
import SeaDisk.ZeroOrder

/-! Identify the spectrum used for the sea polynomial with the kernel in the Fock selection rule, including the complete multiplicity. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
namespace OddVacuum

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

theorem same_count : modeCount r U = nullCount U :=
  Nat.add_right_cancel ((mode_rank r U).trans (null_rank U).symm)

theorem first_weight (h : gaugeDensity r.beta U ≠ 0) {j : ℕ} (d : 2*j = modeCount r U) :
    globalWeight r.beta U j ≠ 0 :=
  first_active r.geometry.even h (d.trans (same_count r U))

theorem selected {j : ℕ} (e : globalWeight r.beta U j ≠ 0) :
    gaugeDensity r.beta U ≠ 0 ∧ ∃ l : ℕ, 2*j = modeCount r U + 4*l := by
  rw [same_count]
  exact SeaDisk.selection r.geometry.even e

theorem even_zero (h : gaugeDensity r.beta U ≠ 0)
    (b : ¬ (4 : ℤ) ∣ indexValue r U) (j : ℕ) :
    globalWeight r.beta U (2*j) = 0 := by
  by_contra e
  obtain ⟨l,g⟩ := (selected r U e).2
  have a := (negative_iff r U h).mp b
  omega

end OddVacuum

#print axioms OddVacuum.same_count
#print axioms OddVacuum.first_weight
#print axioms OddVacuum.selected
#print axioms OddVacuum.even_zero
