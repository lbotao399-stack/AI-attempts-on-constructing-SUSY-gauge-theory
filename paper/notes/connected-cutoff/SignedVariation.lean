import PairDifference
import ContactSelection

/-! # The unsigned variation equals the same-order mass coefficient -/
namespace Paper.Occupied
open MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem signed_variation (hu : Regular U) (j : ℕ) (hj : j ≤ 6*N.val^4) :
    (∑ v : Fin j → Lattice N × Bool,
      ‖fiber cut U (List.ofFn fun i => signedPair (v i)).prod / sigmaConstant N‖) =
      j.factorial * (massPoly cut U).coeff j := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.eq_coe_norm_of_nonneg (signed_product_nonneg cut U hu _)]
  rw [← Finset.sum_div,← map_sum,← signedPair_pow,sigma_coeff cut U hu j hj,
    mul_right_comm,mul_div_cancel_right₀ _ sigmaConstant_ne,
    Complex.ofReal_mul,Complex.ofReal_natCast]

theorem separated_amplitude (hu : Regular U) (V : GaugeField (N*2))
    {j : ℕ} (v : Fin j → Lattice N × Bool) (hd : Function.Injective (fun i => (v i).1)) :
    amplitude cut U (List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod =
      (2:ℂ)^j * (fiber cut U (List.ofFn fun i => signedPair (v i)).prod / sigmaConstant N) := by
  have hnd : ((List.ofFn v).map Prod.fst).Nodup := by
    rw [List.map_ofFn,List.nodup_ofFn]
    exact hd
  have e := shear_word (onSpin chargeConj * overlap cut U) V (List.ofFn v) hnd 1
  rw [map_one,one_mul,one_mul] at e
  simp only [List.map_ofFn,Function.comp_def] at e
  rw [signedPair_product,map_smul,smul_eq_mul,fiber_apply,
    ← berezin_change (shear_kernel cut U) shear_det,e,second_integral]
  have he := physical_reading cut U hu
    (List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod
  change _ * massIntegral N = berezinOn (gaussianOn _ * _) at he
  rw [← he,← mul_div_assoc,← mul_assoc,← mul_pow,mul_one_div_cancel (by norm_num : (2:ℂ) ≠ 0),
    one_pow,one_mul]
  apply (eq_div_iff sigmaConstant_ne).mpr
  unfold sigmaConstant
  ring

theorem separated_amplitude_nonneg (hu : Regular U) (V : GaugeField (N*2))
    {j : ℕ} (v : Fin j → Lattice N × Bool) (hd : Function.Injective (fun i => (v i).1)) :
    0 ≤ amplitude cut U (List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod := by
  rw [separated_amplitude cut U hu V v hd]
  exact mul_nonneg (pow_nonneg (by norm_num) _) (signed_product_nonneg cut U hu v)

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem sigmaSiteMoment_nonneg {j : ℕ} (v : Fin j → Lattice N × Bool) :
    0 ≤ sigmaSiteMoment cut μ v := by
  have hz := sigma_coeff_integral cut h 0 (Nat.zero_le _)
  rw [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] at hz
  rw [sigmaSiteMoment,hz,← div_div,← integral_div]
  apply div_nonneg _ (Complex.nonneg_iff.mpr ⟨massCoeff_nonneg cut h 0,rfl⟩)
  exact integral_nonneg_of_ae (h.mono fun U hu => signed_product_nonneg cut _ hu v)

theorem sigmaSiteMoment_variation (j : ℕ) (hj : j ≤ 6*N.val^4) :
    ∑ v : Fin j → Lattice N × Bool, ‖sigmaSiteMoment cut μ v‖ =
      j.factorial * massCoeff cut μ j / massPartition cut μ 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.eq_coe_norm_of_nonneg (sigmaSiteMoment_nonneg cut h _)]
  rw [← sigmaMoment_sites cut h,sigmaMoment_eq cut h j hj]

end
end Paper.Occupied
