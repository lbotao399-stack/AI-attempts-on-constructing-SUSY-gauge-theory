import D4Bridge.RegulatorDiagonal

/-! A scalar counterexample to synchronizing separate lower limits. Each row has cofinally many zero-cost cutoffs. Even after thinning the rows, a common tail bound can fail. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def disjointCost (i k : ℕ) : ℝ≥0∞ :=
  if k.unpair.1 = i then 0 else (i : ℝ≥0∞)

theorem separate_cost_zero (i : ℕ) : liminf (disjointCost i) atTop = 0 := by
  refine le_antisymm (liminf_le_of_le (h := ?_)) (zero_le _)
  intro b hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  simpa only [disjointCost,Nat.unpair_pair,if_true] using
    hN (Nat.pair i N) (Nat.right_le_pair _ _)

theorem separate_cost_unbounded (u φ : ℕ → ℕ) (hu : StrictMono u) (B : ℝ) :
    ¬ ∀ᶠ i in atTop, ∀ᶠ k in atTop, disjointCost (u i) (φ k) < ENNReal.ofReal B := by
  intro h
  obtain ⟨N,hN⟩ := exists_nat_gt B
  obtain ⟨i,hi⟩ := eventually_atTop.mp (h.and (hu.tendsto_atTop.eventually (eventually_ge_atTop N)))
  have hrow (j : ℕ) (hj : i ≤ j) : ∀ᶠ k in atTop, (φ k).unpair.1 = u j := by
    filter_upwards [(hi j hj).1] with k hk
    by_contra hn
    rw [disjointCost,if_neg hn] at hk
    have small := ENNReal.ofReal_le_ofReal (hN.le.trans
      (Nat.cast_le.mpr (show N ≤ u j from (hi j hj).2)))
    rw [ENNReal.ofReal_natCast] at small
    exact (not_lt_of_ge small) hk
  obtain ⟨k,a,b⟩ := ((hrow i le_rfl).and (hrow (i+1) (Nat.le_succ _))).exists
  exact (hu (Nat.lt_succ_self i)).ne (a.symm.trans b)

#print axioms XuGap.NativeSchwartz.disjointCost
#print axioms XuGap.NativeSchwartz.separate_cost_zero
#print axioms XuGap.NativeSchwartz.separate_cost_unbounded
end XuGap.NativeSchwartz
