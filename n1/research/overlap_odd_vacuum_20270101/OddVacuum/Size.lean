import OrderedIndex.Window

/-! At each fixed period all sufficiently fine lattices satisfy every fixed size requirement. This argument uses only the side identity and the positive lattice spacing. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
namespace OddVacuum

theorem fine (tr : Trajectory) (i k : ℕ) : ∀ᶠ N in atTop, k ≤ tr.size i N := by
  have h : 0 < tr.side i := by
    rw [← tr.lattice_side i 0]
    have := (tr.lattice i 0).lower
    exact mul_pos (by exact_mod_cast (by omega : 0 < (tr.lattice i 0).n)) (tr.a_pos 0)
  have t : Tendsto (fun N => (k:ℝ) * tr.a N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(k:ℝ))).mul tr.a_lim
  filter_upwards [t.eventually (gt_mem_nhds h)] with N e
  change (k:ℝ) * tr.a N < tr.side i at e
  rw [← tr.lattice_side i N] at e
  exact Nat.cast_le.mp (le_of_mul_le_mul_right e.le (tr.a_pos N))

end OddVacuum

#print axioms OddVacuum.fine
