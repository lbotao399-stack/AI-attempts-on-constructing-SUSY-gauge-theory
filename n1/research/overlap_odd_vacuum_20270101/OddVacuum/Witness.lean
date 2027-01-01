import OddVacuum.Literal

/-! In a finite band one original ordered word suffices, even when the competing observables may depend on the links. -/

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
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Exchange LatticeDag.Compact

variable (r : ActualU1FiniteRegulator) {d : ℕ}

theorem quiet_bad (hn : EvenBox r.geometry.n) (t : 6 ≤ d)
    (c : (lastOdd d:ℝ) ≤ capacity r.geometry.n)
    (h : globalMoment r.geometry.n r.beta (lastOdd d) = 0)
    {A : Insertion r.geometry.n} (a : ∀ U, A U ∈ room r.geometry.n d) :
    bad r A = 0 := by
  have m := (order_zero r.geometry.even (every_denominator r.geometry.even r.beta) (lastOdd d)).mp h
  have g : exceptional r A = 0 := by
    funext U
    rw [window r U (a U),OrderedIndex.cut,Pi.zero_apply]
    split
    · rename_i e
      have z : gaugeDensity r.beta U = 0 := by
        by_contra p
        exact (local_visible r U hn t c).mpr ⟨p,e⟩ (m U)
      simp [OrderedIndex.density,z]
    · rfl
  simp [bad,g]

theorem witness (hn : EvenBox r.geometry.n) (t : 6 ≤ d)
    (c : (lastOdd d:ℝ) ≤ capacity r.geometry.n) :
    (∃ U, Changes r d U) ↔
      ∃ xs : List (Slot r.geometry.n), xs.length = lastOdd d ∧
        OrderedIndex.average r (testWord r xs) ≠ 0 := by
  rw [← observable_iff r hn t c, strict_order r.geometry.even]
  constructor
  · intro h
    obtain ⟨xs,l,a,q⟩ := literal r (odd_last d)
    refine ⟨xs,l,?_⟩
    intro z
    rw [a,z,norm_zero,mul_zero] at q
    exact (not_le.mpr (norm_pos_iff.mpr h)) q
  · rintro ⟨xs,l,q⟩ h
    rw [← raw_reading r xs (l.symm ▸ odd_last d)] at q
    apply q
    apply quiet_bad r hn t c h
    intro U
    exact basic (by
      rw [pairs_length,l]
      have e := (last_iff t (odd_last d)).mpr le_rfl
      omega)

end OddVacuum

#print axioms OddVacuum.quiet_bad
#print axioms OddVacuum.witness
