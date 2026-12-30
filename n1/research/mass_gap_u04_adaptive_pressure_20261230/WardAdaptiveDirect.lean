import XuGap.WardAdaptiveEvent

/-!
# Two-sided finite comparison with ordinary weighted event masses
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

variable {b : ℝ} {J : ℕ}

def table (b : ℝ) (J n : ℕ) [NeZero n] :=
  ∑ i : Key J (slotCount n), direct (n:=n) β m b i

theorem table_nn (e : Even n) (b : ℝ) (J : ℕ) : 0 ≤ table β m b J n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (multiplier_pos _ _).le (event_nn _ _ e _ _)

theorem parts (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (he : EndAt (slotCount n) m b J) :
    (∑ i : Key J (slotCount n), part (n := n) β m b i) = mass β m 2 16 b n := by
  unfold part
  rw [← integral_fintype_iUnion (cell_measurable β m e hb)
    (pairwise_cells β m b) (fun _ => (envelope_integrable β m 2 16 b (by decide)).integrableOn),
    cover β m e hm hu hb hs he,Measure.restrict_univ]
  rfl

theorem direct_test (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (he : EndAt (slotCount n) m b J) :
    mass β m 2 16 b n ≤ 2 * Real.exp 4 * table β m b J n ∧
    table β m b J n ≤ 13 * Real.exp 2 * mass β m 2 16 b n := by
  rw [← parts β m e hm hu hb hs he,table, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (part_bounds β m e hm.le hu hb hs i).1,
    Finset.sum_le_sum fun i _ => (part_bounds β m e hm.le hu hb hs i).2⟩

#print axioms XuGap.WardAdaptive.table
#print axioms XuGap.WardAdaptive.table_nn
#print axioms XuGap.WardAdaptive.parts
#print axioms XuGap.WardAdaptive.direct_test

end XuGap.WardAdaptive
