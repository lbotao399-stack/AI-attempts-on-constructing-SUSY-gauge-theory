import OddVacuum.EvenPrice
import OddVacuum.Field

/-! The nonexceptional sector is paid by one even coefficient, with the same original normalization. -/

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

open LatticeCharacter

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) {l : ℕ}

theorem even_field (hn : EvenBox r.geometry.n) (g : Slack r.geometry.n (2*l))
    (a : gaugeDensity r.beta U ≠ 0) (b : (4 : ℤ) ∣ indexValue r U)
    (w : modeCount r U ≤ 2*(2*l)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ seaDensity r.beta m U ≤
      2^(l+1) * entries (SeaDisk.density r.beta U) (2*l) * m^(2*l) := by
  obtain ⟨y,hy⟩ := index_mod_four r U a
  obtain ⟨k,hk⟩ := b
  let i := modeCount r U / 4
  have h := first_weight r U a (show 2*(2*i) = modeCount r U by unfold i; omega)
  have e : globalWeight r.beta U (2*l) ≠ 0 := by
    have v : 2*l = 2*i + 2*(l-i) := by unfold i; omega
    rw [v]
    exact raise_two hn h _ (by rw [← v]; exact g.le)
  have z : ∀ t, entries (SeaDisk.density r.beta U) (2*t+1) = 0 := by
    intro t
    have d : globalWeight r.beta U (2*t+1) = 0 := by
      by_contra d
      obtain ⟨s,u⟩ := (selected r U d).2
      omega
    have c := not_not.mp (mt (active_order r.beta U (2*t+1)).mpr (not_not.mpr d))
    rw [entries,c,Complex.zero_re]
  have p := (lit r.geometry.even _ _ _).mpr e
  obtain ⟨m,u,v,t⟩ := even_price (original_stride r.geometry.even a)
    (density_bright r.geometry.even _ _) z p (two_dominates hn g _ _)
  exact ⟨m,u,v,(real_val r.geometry.even _ _ u v).symm.le.trans t⟩

end OddVacuum

#print axioms OddVacuum.even_field
