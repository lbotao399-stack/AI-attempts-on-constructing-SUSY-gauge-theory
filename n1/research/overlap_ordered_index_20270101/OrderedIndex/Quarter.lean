import OrderedIndex.First

/-! The exact obstruction at an admitted field is the original signed index modulo four. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

theorem quarter_value (a : ℤ) (ha : Even a) :
    Complex.I ^ a = if (4 : ℤ) ∣ a then 1 else -1 := by
  have fourth : Complex.I ^ (4:ℤ) = 1 := by
    change Complex.I ^ (2 * 2 : ℕ) = 1
    rw [pow_mul, Complex.I_sq]
    norm_num
  split
  · next hd =>
      obtain ⟨b,rfl⟩ := hd
      rw [zpow_mul, fourth, one_zpow]
  · next hd =>
      obtain ⟨b,hb⟩ : ∃ b : ℤ, a = 4*b+2 := by
        obtain ⟨c,e⟩ := ha
        exact ⟨a/4, by omega⟩
      rw [hb, zpow_add₀ Complex.I_ne_zero, zpow_mul, fourth, one_zpow, one_mul]
      exact Complex.I_sq

theorem dichotomy (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (P : Obs r.geometry.n) :
    berezin U 0 (order (twist _ Complex.I P)) =
      if (4 : ℤ) ∣ indexValue r U then berezin U 0 (order P) else -berezin U 0 (order P) := by
  rw [axial r U h Complex.I_ne_zero, quarter_value _ (index_even r U h)]
  split <;> simp

theorem quarter_iff (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) :
    (∀ P : Obs r.geometry.n,
      berezin U 0 (order (twist _ Complex.I P)) = berezin U 0 (order P)) ↔
      (4 : ℤ) ∣ indexValue r U := by
  rw [invariant_iff r U h Complex.I_ne_zero, quarter_value _ (index_even r U h)]
  split <;> simp_all
  norm_num

end OrderedIndex

#print axioms OrderedIndex.quarter_value
#print axioms OrderedIndex.dichotomy
#print axioms OrderedIndex.quarter_iff
