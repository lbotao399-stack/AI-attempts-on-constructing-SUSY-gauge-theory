import OrderedIndex.Array
import XuGap.QuarterIndex

/-! The negative quarter determinant is read off from the actual mode count. The upper cutoff is a slot bound, not a mass threshold. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

theorem negative_iff (ha : gaugeDensity r.beta U ≠ 0) :
    ¬ (4 : ℤ) ∣ indexValue r U ↔ modeCount r U % 4 = 2 := by
  obtain ⟨l,hl⟩ := index_mod_four r U ha
  obtain ⟨k,hk⟩ := index_even r U ha
  omega

theorem negative_det (ha : gaugeDensity r.beta U ≠ 0) :
    (rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det = -1 ↔ modeCount r U % 4 = 2 := by
  rw [quarter_det r U ha, ← negative_iff r U ha]
  rcases quarter_dichotomy r U ha with ⟨h,d⟩ | ⟨h,d⟩
  · norm_num [h,d]
  · simp [h,d]

def visible (d m : ℕ) : Prop := m % 4 = 2 ∧ 3 * m ≤ d

instance (d m : ℕ) : Decidable (visible d m) := by unfold visible; infer_instance

def cut (d : ℕ) (A : Insertion r.geometry.n) (V : r.gaugeConfig) : ℂ :=
  if visible d (modeCount r V) then density r A V else 0

theorem window {d : ℕ} {A : Insertion r.geometry.n} (hc : A U ∈ room r.geometry.n d) :
    exceptional r A U = cut r d A U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [cut,exceptional,density,ha]
  by_cases hq : (4 : ℤ) ∣ indexValue r U
  · have h := mt (negative_iff r U ha).mpr (not_not.mpr hq)
    simp [cut,exceptional,hq,visible,h]
  have h := (negative_iff r U ha).mp hq
  by_cases e : 3 * modeCount r U ≤ d
  · simp [cut,exceptional,hq,visible,h,e]
  have g := above_ceiling r U ha hc (lt_of_not_ge e)
  simp [cut,exceptional,hq,density,g]

theorem single {d : ℕ} (ha : gaugeDensity r.beta U ≠ 0) (hd : d < 18)
    (h : visible d (modeCount r U)) :
    modeCount r U = 2 ∧ (indexValue r U = 2 ∨ indexValue r U = -2) := by
  obtain ⟨l,hl⟩ := index_mod_four r U ha
  have hi := abs_le.mp (index_bound r U ha)
  unfold visible at h
  omega

end OrderedIndex

#print axioms OrderedIndex.negative_iff
#print axioms OrderedIndex.negative_det
#print axioms OrderedIndex.window
#print axioms OrderedIndex.single
