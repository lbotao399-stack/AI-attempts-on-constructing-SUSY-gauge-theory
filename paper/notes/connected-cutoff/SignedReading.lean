import SignedVariation
import OrbitMass
import ThermalReading

/-! # The separated signed pairs in the expectation of the original theory -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {j : ℕ}

theorem sharpLaw_expectation (clip : YM.RG.Clip) (b t : ℝ) (ht : t ≤ 1/2000)
    (O : GaugeField (N*2) → Grassmann N) :
    expectation 0 (actionCutoff t b (flowAction clip)) O =
      baseMoment (opposite N) (sharpLaw N clip b t) O /
        (massPartition (opposite N) (sharpLaw N clip b t) 0 : ℂ) := by
  rw [baseMoment,sharpLaw_integral,sharpLaw_vacuum_eq _ clip b t ht]
  symm
  apply sea_expectation
  intro U hU
  apply collar_regular ht
  apply (faceMask_iff U t).mp
  by_contra hn
  exact hU (by rw [bare_weight,if_neg hn])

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
