import OddVacuum.Ratio
import OddVacuum.Support

/-! A configuration may be exceptional even where the vacuum density is zero. The comparison uses the positive mass only at that configuration and never divides by its vacuum. -/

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

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) {l : ℕ}

theorem optimized (hn : EvenBox r.geometry.n) (g : Slack r.geometry.n (2*l+1))
    (a : gaugeDensity r.beta U ≠ 0) (b : ¬ (4 : ℤ) ∣ indexValue r U)
    (w : modeCount r U ≤ 2*(2*l+1)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ seaDensity r.beta m U ≤
      2^(l+1) * entries (SeaDisk.density r.beta U) (2*l+1) * m^(2*l+1) := by
  have e := (local_support r U hn (show Odd (2*l+1) from ⟨l,rfl⟩) g.le).mpr ⟨a,w,b⟩
  have z : ∀ i, entries (SeaDisk.density r.beta U) (2*i) = 0 := by
    intro i
    have h := even_zero r U a b i
    have c := not_not.mp (mt (active_order r.beta U (2*i)).mpr (not_not.mpr h))
    rw [entries,c,Complex.zero_re]
  have p := (lit r.geometry.even _ _ _).mpr e
  obtain ⟨m,u,v,t⟩ := local_price (original_stride r.geometry.even a)
    (density_bright r.geometry.even _ _) z p (two_dominates hn g _ _)
  exact ⟨m,u,v,(real_val r.geometry.even _ _ u v).symm.le.trans t⟩

end OddVacuum

#print axioms OddVacuum.optimized
