import XuGap.WardAdaptiveCancel

/-!
# A necessary and sufficient finite probability bound up to fixed constants
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.Measured.Sea (total)
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

variable {A C b : ℝ} {J : ℕ}

theorem factor_row (e : Even n) (hm : 0 < m) (hb : 0 < b)
    (hs : 2*b^2 < 1) (hf : Flat β m A C b n) (i : Key J (slotCount n)) :
    squarePart (n:=n) β m b i / total n β m ≤
        Real.exp (3*C) * overlapPart (n:=n) β m b i ∧
    overlapPart (n:=n) β m b i ≤
        Real.exp (3*C) * (squarePart (n:=n) β m b i / total n β m) := by
  have hv : 0 < vAt b i := (slot_range hb hs _).1
  have hu : vAt b i ≤ b^2 :=
    pow_le_pow_left₀ (radius_pos hb _).le (radius_le hb.le _) _
  have hx := flat_bounds β m e hm hs hf hv hu
  have hy := overlap_nn (n:=n) β m b i
  rw [physical_row β m e hb hs i,← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right hx.1 hy,?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 hy

theorem factor_table (e : Even n) (hm : 0 < m) (hb : 0 < b)
    (hs : 2*b^2 < 1) (hf : Flat β m A C b n) (J : ℕ) :
    paired β m b J n / total n β m ≤ Real.exp (3*C) * overlapSum β m b J n ∧
    overlapSum β m b J n ≤ Real.exp (3*C) * (paired β m b J n / total n β m) := by
  rw [paired,overlapSum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (factor_row β m e hm hb hs hf i).1,
    Finset.sum_le_sum fun i _ => (factor_row β m e hm hb hs hf i).2⟩

theorem equivalent (e : Even n) (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b)
    (hs : 2*b^2 < 1) (he : EndAt (slotCount n) m b J) (hf : Flat β m A C b n) :
    mass β m 2 16 b n / total n β m ≤
        2 * Real.exp (4+3*C) * overlapSum β m b J n ∧
    overlapSum β m b J n ≤
        26 * Real.exp (2+3*C) * (mass β m 2 16 b n / total n β m) := by
  have h := normalized_test β m e hm hu hb hs he
  have k := factor_table β m e hm hb hs hf J
  rw [Real.exp_add,Real.exp_add]
  constructor
  · exact h.1.trans ((mul_le_mul_of_nonneg_left k.1 (by positivity : 0 ≤ 2*Real.exp 4)).trans_eq
      (by ring))
  · exact k.2.trans ((mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le).trans_eq (by ring))

#print axioms XuGap.WardAdaptive.factor_row
#print axioms XuGap.WardAdaptive.factor_table
#print axioms XuGap.WardAdaptive.equivalent

end XuGap.WardAdaptive
