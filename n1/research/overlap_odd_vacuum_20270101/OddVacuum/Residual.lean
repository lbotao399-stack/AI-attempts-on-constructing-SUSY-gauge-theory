import OddVacuum.EvenField
import OddVacuum.Bound

/-! The complementary contribution has an even majorant. Both terms keep the vacuum at mass zero. -/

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

variable (r : ActualU1FiniteRegulator) {A : Insertion r.geometry.n} (U : r.gaugeConfig)
    {d j : ℕ}

def balance (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n) :=
  OrderedIndex.density r A - exceptional r A

theorem pointwise_even (hn : EvenBox r.geometry.n) (o : Even j) (c : Slack r.geometry.n j)
    (e : A U ∈ room r.geometry.n d) (b : d ≤ 6*j) :
    ‖balance r A U‖ ≤ cost j * totalCoeffs (A U) * entries (SeaDisk.density r.beta U) j := by
  have right := mul_nonneg (mul_nonneg (cost_pos j).le (total_nn (A U)))
    (entries_nn (density_bright r.geometry.even r.beta U) j)
  rw [balance,Pi.sub_apply,exceptional]
  split
  · rename_i t
    rw [sub_zero]
    by_cases a : gaugeDensity r.beta U = 0
    · simp only [OrderedIndex.density,a,Complex.ofReal_zero,zero_mul,norm_zero]
      exact right
    by_cases f : modeCount r U ≤ 2*j
    · obtain ⟨l,hl⟩ := o
      rw [← two_mul] at hl
      subst j
      obtain ⟨m,p,u,h⟩ := even_field r U hn c a t f
      refine (after_cancel r U a e b p u h).trans_eq ?_
      rw [cost,show (2*l)/2 = l by omega]
      ring
    · rw [OrderedIndex.density,above_ceiling r U a e (by omega),mul_zero,norm_zero]
      exact right
  · rw [sub_self,norm_zero]; exact right

end OddVacuum

#print axioms OddVacuum.pointwise_even
