import OrderedIndex.Window

/-! Rank-nullity on the actual regulator, with its literal massless overlap operator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
namespace OddVacuum

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

theorem mode_rank : modeCount r U + (overlap U).rank = slotCount r.geometry.n := by
  rw [modeCount,fixed_massless_literal,add_comm,Matrix.rank,LinearMap.finrank_range_add_finrank_ker]
  simp [Module.finrank_pi, Slot, Site, slotCount, Fintype.card_fun]

theorem mode_even (h : gaugeDensity r.beta U ≠ 0) : Even (modeCount r U) := by
  obtain ⟨k,hk⟩ := index_mod_four r U h
  obtain ⟨l,hl⟩ := index_even r U h
  exact ⟨modeCount r U / 2, by omega⟩

end OddVacuum

#print axioms OddVacuum.mode_rank
#print axioms OddVacuum.mode_even
