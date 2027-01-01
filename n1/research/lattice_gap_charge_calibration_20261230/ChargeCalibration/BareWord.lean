import ChargeCalibration.Law

namespace ChargeCalibration
open MeasureTheory LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n] (F : Law n)

noncomputable def bareWord (U : Config n) : Obs n := (bare (F.face U) : ℂ) • 1

theorem bare_good : bareWord F ∈ Compact.Good n := by
  have hc : Continuous (fun U => bare (F.face U)) := by
    simp only [bare_eq]
    exact continuous_const.sub (continuous_action _ F.shape)
  exact Compact.good_smul (Complex.continuous_ofReal.comp hc) _

theorem empty_A (n : ℕ) [NeZero n] (β : ℝ) : value (lawA n) β 1 = plainValue n β := by
  simp only [value, lawA, Pi.one_apply, LatticeGap.berezin_one]
  rfl

theorem empty_P (n : ℕ) [NeZero n] (β : ℝ) : value (lawP n) β 1 = twistedValue n β := rfl

theorem bare_value (β : ℝ) : value F β (bareWord F) =
    inserted F.face (fun U => F.fermion U 1) β := by
  simp only [value, bareWord, map_smul, smul_eq_mul, inserted]
  apply congrArg Complex.re
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _

theorem bare_A (n : ℕ) [NeZero n] (β : ℝ) :
    value (lawA n) β (bareWord (lawA n)) = plainInsertion n β := by
  rw [bare_value]
  simp only [lawA, LatticeGap.berezin_one]
  rfl

theorem bare_P (n : ℕ) [NeZero n] (β : ℝ) :
    value (lawP n) β (bareWord (lawP n)) = twistedInsertion n β :=
  bare_value (lawP n) β

theorem value_sum {ι : Type*} [Fintype ι] (β : ℝ) (O : ι → Config n → Obs n)
    (hO : ∀ j, O j ∈ Compact.Good n) :
    value F β (∑ j, O j) = ∑ j, value F β (O j) := by
  simp only [value, Finset.sum_apply, map_sum, Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _ => F.integrable β (O j) (hO j)), Complex.re_sum]

end ChargeCalibration

#print axioms ChargeCalibration.bare_good
#print axioms ChargeCalibration.empty_A
#print axioms ChargeCalibration.empty_P
#print axioms ChargeCalibration.bare_value
#print axioms ChargeCalibration.bare_A
#print axioms ChargeCalibration.bare_P
#print axioms ChargeCalibration.value_sum
