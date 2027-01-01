import OddVacuum.Increase
import OddVacuum.Band
import OrderedIndex.Saturate

/-! A single odd derivative detects precisely the eligible sign defect at a fixed field, before any integration. -/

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

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) {j d : ℕ}

theorem local_support (hn : EvenBox r.geometry.n) (o : Odd j)
    (c : (j:ℝ) ≤ capacity r.geometry.n) :
    globalWeight r.beta U j ≠ 0 ↔
      gaugeDensity r.beta U ≠ 0 ∧ modeCount r U ≤ 2*j ∧ ¬ (4 : ℤ) ∣ indexValue r U := by
  obtain ⟨k,hk⟩ := o
  constructor
  · intro h
    obtain ⟨a,l,b⟩ := selected r U h
    exact ⟨a,by omega,(negative_iff r U a).mpr (by omega)⟩
  · rintro ⟨a,u,b⟩
    have w := (negative_iff r U a).mp b
    let i := modeCount r U / 2
    have h := first_weight r U a (show 2*i = modeCount r U by unfold i; omega)
    have e : j = i+2*((j-i)/2) := by unfold i; omega
    exact (show globalWeight r.beta U j ≠ 0 by
      rw [e]
      exact raise_two hn h _ (by rwa [← e]))

theorem local_visible (hn : EvenBox r.geometry.n) (t : 6 ≤ d)
    (c : (lastOdd d:ℝ) ≤ capacity r.geometry.n) :
    globalWeight r.beta U (lastOdd d) ≠ 0 ↔
      gaugeDensity r.beta U ≠ 0 ∧ visible d (modeCount r U) := by
  rw [local_support r U hn (odd_last d) c, band_iff]
  refine and_congr_right fun a => ?_
  rw [negative_iff r U a]
  exact ⟨fun g => ⟨t,g.2,g.1⟩,fun g => ⟨g.2.2,g.2.1⟩⟩

end OddVacuum

#print axioms OddVacuum.local_support
#print axioms OddVacuum.local_visible
