import XuGap.WardDefectRestricted

/-!
# Exact cost of the possible index-two exceptional class
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.WardDefect

def exceptional (j : ℤ) : ℝ := if j.natAbs = 2 then 1 else 0

theorem even_split (j : ℤ) (he : Even j) :
    (j:ℝ)^2 = chargedSquare j + 4 * exceptional j := by
  by_cases hn : 4 ≤ j.natAbs
  · rw [charged_high j hn,exceptional,if_neg (by omega),mul_zero,add_zero]
  rw [charged_low j (by omega)]
  obtain ⟨k,hk⟩ := he
  have hh : j = -2 ∨ j = 0 ∨ j = 2 := by omega
  rcases hh with rfl|rfl|rfl <;> norm_num [exceptional]

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def pairProbability := ∫ U, exceptional (indexValue r U) ∂law r m

theorem pair_integrable (hm : 0 < m) :
    Integrable (fun U => exceptional (indexValue r U)) (law r m) := by
  have hi := integrable_charge r m hm (continuous_id.pow 2)
  have hj := integrable_charge r m hm charged_continuous
  apply ((hi.sub hj).div_const 4).congr
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  change ((indexValue r U:ℝ)^2 - chargedSquare (indexValue r U))/4 = _
  rw [even_split _ (index_even r U hu)]
  ring

theorem index_split (hm : 0 < m) :
    (∫ U, (indexValue r U:ℝ)^2 ∂law r m) =
      (∫ U, chargedSquare (indexValue r U) ∂law r m) + 4 * pairProbability r m := by
  rw [pairProbability,← integral_const_mul,
    ← integral_add (integrable_charge r m hm charged_continuous)
      ((pair_integrable r m hm).const_mul _)]
  apply integral_congr_ae
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  exact even_split _ (index_even r U hu)

theorem no_pair (h : ∀ U, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U) :
    pairProbability r m = 0 := by
  unfold pairProbability
  apply integral_eq_zero_of_ae
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  obtain ⟨k,hk⟩ := h U hu
  exact if_neg (show (indexValue r U).natAbs ≠ 2 by omega)

#print axioms XuGap.WardDefect.exceptional
#print axioms XuGap.WardDefect.even_split
#print axioms XuGap.WardDefect.pairProbability
#print axioms XuGap.WardDefect.pair_integrable
#print axioms XuGap.WardDefect.index_split
#print axioms XuGap.WardDefect.no_pair

end XuGap.WardDefect
