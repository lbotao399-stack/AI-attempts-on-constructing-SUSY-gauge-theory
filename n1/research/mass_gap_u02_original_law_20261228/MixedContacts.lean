import XuGap.MixedProducts

/-!
# The contact identity in any sector and history, with moving physical rows

All scalar insertions stay inside their respective integrals. A
sector restriction uses the same original denominator as its complement.
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k j : ℕ} {r : ActualU1FiniteRegulator}

theorem mixedRead_contact (F : FlagRule r.gaugeConfig)
    (b : Fin j → Bool) (A : Set r.gaugeConfig)
    {s : r.gaugeConfig → ℂ} {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    {u f : r.gaugeConfig → r.slots → ℂ} (hs : onOriginal r s) (hB : onOriginal r B)
    (hu : onOriginal r u) (hf : onOriginal r f) :
    mixedRead r F b A s (fun U => appendedRows (B U) (u U) (r.physicalEquationRow U (f U))) =
      mixedRead r F b A (fun U => s U * (u U ⬝ᵥ equationVector r.spacing (f U))) B -
      ∑ i, mixedRead r F b A
        (fun U => s U * (B U *ᵥ equationVector r.spacing (f U)) i)
        (fun U => (B U).updateRow i (u U)) := by
  have hv := onOriginal_vector hf
  have h1 := mixedRead_integrable F b A (onOriginal_mul hs (onOriginal_contact hu hv)) hB
  have hi (i : Fin k) (_ : i ∈ Finset.univ) :=
    mixedRead_integrable F b A (onOriginal_mul hs (onOriginal_occupied hB hv i))
      (onOriginal_replacement hB hu i)
  simp only [mixedRead,← Finset.sum_div,← sub_div]
  rw [← integral_finset_sum _ hi,← integral_sub h1 (integrable_finset_sum _ hi)]
  apply congrArg (fun z => z / actualU1VacuumDenominator r)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  simp only [originalWeighted,originalProduct_contact,mul_sub,Finset.mul_sum,smul_sub,
    Finset.smul_sum,mul_assoc]
  rw [mul_comm (originalProduct r U (B U))]

theorem mixedRead_separated (r : ActualU1FiniteRegulator) (F : FlagRule r.gaugeConfig)
    (b : Fin j → Bool) (A : Set r.gaugeConfig)
    (s : r.gaugeConfig → ℂ) (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (u f : r.gaugeConfig → r.slots → ℂ)
    (hu : ∀ U, separatedSlots (u U) (f U))
    (hb : ∀ U i, separatedSlots (B U i) (f U)) :
    mixedRead r F b A s (fun U => appendedRows (B U) (u U) (r.physicalEquationRow U (f U))) =
      0 := by
  have he (U : r.gaugeConfig) (i : Fin k) : (B U *ᵥ equationVector r.spacing (f U)) i = 0 :=
    separatedSlots_contact r.spacing (hb U i)
  simp only [mixedRead,originalWeighted,originalProduct_contact,he,separatedSlots_contact _ (hu _),
    mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,smul_zero,integral_zero,zero_div]

end XuGap

#print axioms XuGap.mixedRead_contact
#print axioms XuGap.mixedRead_separated
