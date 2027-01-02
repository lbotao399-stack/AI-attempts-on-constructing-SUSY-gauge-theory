import SignedVariation
import ThermalReading

/-! # The separated signed pairs in the expectation of the original theory -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {j : ℕ}

variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem separated_integrable (v : Fin j → Lattice N × Bool)
    (hd : Function.Injective (fun i => (v i).1)) :
    Integrable (fun U => amplitude cut (fermionLinks U)
      (List.ofFn fun i => latticeField (v i).1 U (.bilinear (v i).2)).prod) μ := by
  refine (((sigma_fiber_integrable cut h (List.ofFn fun i => signedPair (v i)).prod).div_const
    (sigmaConstant N)).const_mul ((2:ℂ)^j)).congr ?_
  filter_upwards [h] with U hu
  exact (separated_amplitude cut _ hu U v hd).symm

theorem separated_reading (v : Fin j → Lattice N × Bool)
    (hd : Function.Injective (fun i => (v i).1)) :
    baseMoment cut μ (fun U =>
      (List.ofFn fun i => latticeField (v i).1 U (.bilinear (v i).2)).prod) /
      (massPartition cut μ 0 : ℂ) = (2:ℂ)^j * sigmaSiteMoment cut μ v := by
  have hz := sigma_coeff_integral cut h 0 (Nat.zero_le _)
  rw [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,← mass_partition_zero cut h] at hz
  rw [sigmaSiteMoment,hz,← div_div,← mul_div_assoc,← integral_div,← integral_const_mul]
  exact congrArg (fun z : ℂ => z / (massPartition cut μ 0 : ℂ))
    (integral_congr_ae (h.mono fun U hu => separated_amplitude cut _ hu U v hd))

end
end Paper.Occupied
