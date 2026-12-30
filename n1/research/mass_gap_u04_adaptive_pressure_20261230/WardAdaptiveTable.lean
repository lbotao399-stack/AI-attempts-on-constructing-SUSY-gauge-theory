import XuGap.WardAdaptiveRestricted

/-!
# Degree-sixteen pressure from a finite table of two-mass restricted totals
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.Measured.Sea (total total_pos)
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

variable {b : ℝ} {J : ℕ}

def paired (b : ℝ) (J n : ℕ) [NeZero n] :=
  ∑ i : Key J (slotCount n), squarePart (n:=n) β m b i

theorem tables (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (J : ℕ) :
    table β m b J n ≤ paired β m b J n ∧ paired β m b J n ≤ 2 * table β m b J n := by
  rw [table,paired,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (squarePart_bounds β m e hm hu hb hs i).1,
    Finset.sum_le_sum fun i _ => (squarePart_bounds β m e hm hu hb hs i).2⟩

theorem paired_test (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (he : EndAt (slotCount n) m b J) :
    mass β m 2 16 b n ≤ 2 * Real.exp 4 * paired β m b J n ∧
    paired β m b J n ≤ 26 * Real.exp 2 * mass β m 2 16 b n := by
  have h := direct_test β m e hm hu hb hs he
  have ht := tables β m e hm.le hu hb hs J
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left ht.1 (by positivity)),
    ht.2.trans ((mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))⟩

theorem normalized_test (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (he : EndAt (slotCount n) m b J) :
    mass β m 2 16 b n / total n β m ≤ 2 * Real.exp 4 * (paired β m b J n / total n β m) ∧
    paired β m b J n / total n β m ≤ 26 * Real.exp 2 * (mass β m 2 16 b n / total n β m) := by
  have h := paired_test β m e hm hu hb hs he
  have ht := (total_pos β m e hm).le
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 ht,div_le_div_of_nonneg_right h.2 ht⟩

#print axioms XuGap.WardAdaptive.paired
#print axioms XuGap.WardAdaptive.tables
#print axioms XuGap.WardAdaptive.paired_test
#print axioms XuGap.WardAdaptive.normalized_test

end XuGap.WardAdaptive
