import XuGap.WardAdaptiveCrossing
import XuGap.WardDefectFloor
import XuGap.WardGramMoment

/-!
# A deterministic finite end of the search at any strictly positive starting mass
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

def EndAt (N : ℕ) (m b : ℝ) (J : ℕ) : Prop := (N:ℝ) * b^4 ≤ 2^J * (16*m^4)

theorem end_exists (N : ℕ) {m : ℝ} (hm : 0 < m) (b : ℝ) : ∃ J, EndAt N m b J := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((N:ℝ) * b^4 / (16*m^4)) (by norm_num : (1:ℝ)<2)
  exact ⟨J,((div_lt_iff₀ (by positivity)).mp hJ).le⟩

theorem power_end {N J : ℕ} {b : ℝ} (h : EndAt N m b J) :
    (N:ℝ) * radius b J ^ 4 ≤ 16*m^4 := by
  unfold EndAt at h
  rw [radius_formula b J, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem cap_end {J : ℕ} {b : ℝ} (hm : 0 < m) (hu : m ≤ 1)
    (hb : 0 < b) (h : EndAt (slotCount n) m b J) (U : Config n) (hp : gaugeDensity β U ≠ 0) :
    count (kernel U m) 2 (radius b J) ≤ 16 := by
  let t := radius b J
  have ht : 0 < t := radius_pos hb J
  have hf (i : Fin (slotCount n)) :
      fraction (kernel U m) 2 t i ≤ t^4 / m^4 := by
    have h₁ := mass_floor β U m hp hm.le hu i
    have h₂ : m^4 ≤ levels (kernel U m) i ^ 2 := by
      rw [← singular_sq,← pow_mul]
      exact pow_le_pow_left₀ hm.le h₁ 4
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (h₂.trans (le_add_of_nonneg_right (pow_nonneg ht.le _)))
  calc
    _ ≤ ∑ _i : Fin (slotCount n), t^4 / m^4 := Finset.sum_le_sum fun i _ => hf i
    _ ≤ 16 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      exact power_end m h

#print axioms XuGap.WardAdaptive.EndAt
#print axioms XuGap.WardAdaptive.end_exists
#print axioms XuGap.WardAdaptive.power_end
#print axioms XuGap.WardAdaptive.cap_end

end XuGap.WardAdaptive
