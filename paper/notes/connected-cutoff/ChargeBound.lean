import ChargeMoments
import PrefixMoment

/-! # One physical moment controlling all mixed columns of a fixed length -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {k : ℕ} (cut : Lattice N)

theorem amplitude_charge_moment (U : GaugeField N) (h : Regular U)
    (j : ℕ) (hj : j ≤ 6*N.val^4) :
    amplitude cut U (form (onSpin chargeConj)^j) =
      Complex.ofReal ((j.factorial:ℝ) * ∑ i ∈ Finset.range (j+1),
        (massPoly cut U).coeff i * ((6*N.val^4-i).choose (j-i):ℝ)) := by
  apply mul_right_cancel₀ (mass_ne (N:=N))
  rw [physical_reading cut U h,physical_charge_moment cut U h j hj]
  push_cast
  ring

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem baseMoment_charge (j : ℕ) (hj : j ≤ 6*N.val^4) :
    baseMoment cut μ (fun _ => form (onSpin chargeConj)^j) =
      Complex.ofReal ((j.factorial:ℝ) * ∑ i ∈ Finset.range (j+1),
        massCoeff cut μ i * ((6*N.val^4-i).choose (j-i):ℝ)) := by
  unfold baseMoment massCoeff
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (massCoeff_integrable cut h i).mul_const _),
    ← integral_const_mul,← integral_complex_ofReal]
  exact integral_congr_ae (h.mono fun U hu => amplitude_charge_moment cut _ hu j hj)

theorem massCoeff_sum_le_charge (j : ℕ) (hj : j ≤ 6*N.val^4) :
    ∑ i ∈ Finset.range (j+1), massCoeff cut μ i ≤
      ‖baseMoment cut μ (fun _ => form (onSpin chargeConj)^j)‖ / (j.factorial:ℝ) := by
  have hp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [baseMoment_charge cut h j hj,Complex.norm_real,Real.norm_eq_abs,le_div_iff₀ hp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) (le_abs_self _)
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_mul_of_one_le_right (massCoeff_nonneg cut h i)
  exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hj i)

theorem mixed_bound_by_charge (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (hk : 4*k ≤ 6*N.val^4) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor 1 a) *
        (‖baseMoment cut μ (fun _ => form (onSpin chargeConj)^(4*k))‖ /
          ((4*k).factorial:ℝ)) := by
  exact (moment_mass_prefix cut h x l Z).trans (mul_le_mul_of_nonneg_left
    (massCoeff_sum_le_charge cut h (4*k) hk) (Finset.prod_nonneg fun _ _ =>
      Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
        (minorFieldFactor_nonneg zero_le_one a)))

end
end Paper.Occupied
