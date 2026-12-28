import XuGap.SignedWeights

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Equality of the two partition functions detects every admitted obstruction
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def massZ (m : ℝ) := (denominator (n := r.geometry.n) r.beta m).re

theorem massZ_eq (m : ℝ) :
    massZ r m = ∫ U, massWeight r m U ∂linkMeasure r.geometry.n := by
  rw [massZ,mass_denominator r m,Complex.ofReal_re]

theorem massZ_cast (m : ℝ) :
    (massZ r m:ℂ) = denominator (n := r.geometry.n) r.beta m := by
  rw [massZ_eq,mass_denominator r m]

variable (m : ℝ) (hm : 0 < m)
include hm

theorem massZ_pos : 0 < massZ r m := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  rw [massZ_eq]
  exact (mass_weight_continuous r m).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (nonnegative_mass_weight r m hm)
    (positive_mass_weight r m hm 1 (density_at_one r.geometry.n r.beta).ne').ne'

theorem signed_upper : massZ r (-m) ≤ massZ r m := by
  rw [massZ_eq,massZ_eq]
  apply integral_mono (mass_integrable r _) (mass_integrable r _)
  intro U
  rw [sign_weight]
  split
  · exact le_rfl
  · exact neg_le_self (nonnegative_mass_weight r m hm U)

theorem signed_lower : -massZ r m < massZ r (-m) := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  rw [neg_lt_iff_pos_add',massZ_eq,massZ_eq,← integral_add (mass_integrable r m)
    (mass_integrable r (-m))]
  have c : Continuous (fun U => massWeight r m U + massWeight r (-m) U) :=
    (mass_weight_continuous r _).add (mass_weight_continuous r _)
  have t : ∀ U, 0 ≤ massWeight r m U + massWeight r (-m) U := by
    intro U
    rw [sign_weight]
    split
    · exact add_nonneg (nonnegative_mass_weight r m hm U) (nonnegative_mass_weight r m hm U)
    · rw [add_neg_cancel]
  have h := (regular_sector r 1).mpr (flat_weight r)
  have b := positive_mass_weight r m hm 1 h.1
  have l : 0 < massWeight r m 1 + massWeight r (-m) 1 := by
    rw [sign_weight,index_zero r 1 h.1 h.2,if_pos (dvd_zero _)]
    exact add_pos b b
  exact c.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) t l.ne'

theorem sign_defect (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
    (h : ¬ (4:ℤ) ∣ indexValue r U) : massZ r (-m) < massZ r m := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  rw [← sub_pos,massZ_eq,massZ_eq,← integral_sub (mass_integrable r _) (mass_integrable r _)]
  have c : Continuous (fun V => massWeight r m V - massWeight r (-m) V) :=
    (mass_weight_continuous r _).sub (mass_weight_continuous r _)
  have t : ∀ V, 0 ≤ massWeight r m V - massWeight r (-m) V := by
    intro V
    rw [sign_weight]
    split
    · rw [sub_self]
    · rw [sub_neg_eq_add]
      exact add_nonneg (nonnegative_mass_weight r m hm V) (nonnegative_mass_weight r m hm V)
  have b := positive_mass_weight r m hm U ha
  have l : 0 < massWeight r m U - massWeight r (-m) U := by
    rw [sign_weight,if_neg h,sub_neg_eq_add]
    exact add_pos b b
  exact c.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) t l.ne'

theorem partition_index_iff :
    denominator (n := r.geometry.n) r.beta (-m) = denominator (n := r.geometry.n) r.beta m ↔
      ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U := by
  rw [← massZ_cast r (-m),← massZ_cast r m,Complex.ofReal_inj]
  constructor
  · intro eq U ha
    by_contra h
    exact (sign_defect r m hm U ha h).ne eq
  · intro h
    rw [massZ_eq,massZ_eq]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro U
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [massWeight,ha]
    rw [sign_weight,if_pos (h U ha)]

#print axioms XuGap.OriginalMeasure.massZ_eq
#print axioms XuGap.OriginalMeasure.massZ_cast
#print axioms XuGap.OriginalMeasure.massZ_pos
#print axioms XuGap.OriginalMeasure.signed_upper
#print axioms XuGap.OriginalMeasure.signed_lower
#print axioms XuGap.OriginalMeasure.sign_defect
#print axioms XuGap.OriginalMeasure.partition_index_iff

end XuGap.OriginalMeasure
