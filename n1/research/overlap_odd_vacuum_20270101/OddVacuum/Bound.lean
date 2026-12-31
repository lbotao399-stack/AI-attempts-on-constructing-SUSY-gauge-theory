import OddVacuum.Sharp

/-! A single odd density coefficient bounds every ordered anomaly in a fixed slot window. This estimate is uniform over measurable and nonmeasurable choices at a point. -/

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

def cost (j : ℕ) := (2:ℝ)^(j/2+1) * ((2*j).factorial:ℝ)

theorem cost_pos (j : ℕ) : 0 < cost j := by
  unfold cost
  positivity

theorem total_nn {n : ℕ} (P : Obs n) : 0 ≤ totalCoeffs P := by
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

variable (r : ActualU1FiniteRegulator) {A : Insertion r.geometry.n} (U : r.gaugeConfig)
    {d j : ℕ}

theorem pointwise (hn : EvenBox r.geometry.n) (o : Odd j) (c : Slack r.geometry.n j)
    (e : A U ∈ room r.geometry.n d) (b : d ≤ 6*j) :
    ‖exceptional r A U‖ ≤ cost j * totalCoeffs (A U) *
      entries (SeaDisk.density r.beta U) j := by
  have right := mul_nonneg (mul_nonneg (cost_pos j).le (total_nn (A U)))
    (entries_nn (density_bright r.geometry.even r.beta U) j)
  rw [window r U e]
  by_cases a : gaugeDensity r.beta U = 0
  · simp only [OrderedIndex.cut,OrderedIndex.density,a,Complex.ofReal_zero,zero_mul,ite_self,norm_zero]
    exact right
  by_cases v : visible d (modeCount r U)
  · rw [OrderedIndex.cut,if_pos v]
    have z := (negative_iff r U a).mpr v.1
    obtain ⟨l,rfl⟩ := o
    obtain ⟨m,p,u,h⟩ := optimized r U hn c a z (by have := v.2; omega)
    refine (after_cancel r U a e b p u h).trans_eq ?_
    rw [cost,show (2*l+1)/2 = l by omega]
    ring
  · rw [OrderedIndex.cut,if_neg v,norm_zero]
    exact right

end OddVacuum

#print axioms OddVacuum.cost_pos
#print axioms OddVacuum.total_nn
#print axioms OddVacuum.pointwise
