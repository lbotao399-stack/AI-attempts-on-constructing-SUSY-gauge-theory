import SigmaParity
import MassZero

/-! # Equivalence with the moment bound on even integrated chiral products -/
namespace Paper.Occupied
open MeasureTheory Filter
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

def sigmaMoment (μ : Measure (GaugeField (N*2))) (j : ℕ) : ℂ :=
  (∫ U, fiber cut (fermionLinks U) (form (onSpin chargeConj) ^ j) ∂μ) /
    ∫ U, fiber cut (fermionLinks U) 1 ∂μ

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (h0 : 0 < massPartition cut μ 0)

include h in
theorem sigmaMoment_eq (j : ℕ) (hj : j ≤ 6*N.val^4) :
    sigmaMoment cut μ j = Complex.ofReal
      ((j.factorial:ℝ) * massCoeff cut μ j / massPartition cut μ 0) := by
  have hz := sigma_coeff_integral cut h 0 (Nat.zero_le _)
  rw [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,← mass_partition_zero cut h] at hz
  rw [sigmaMoment,sigma_coeff_integral cut h j hj,hz,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm _ (sigmaConstant N),mul_assoc,
    mul_div_mul_left _ _ sigmaConstant_ne]

include h h0 in
theorem sigmaMoment_bound_iff (j : ℕ) (hj : j ≤ 6*N.val^4) (A : ℝ) :
    ‖sigmaMoment cut μ j‖ ≤ j.factorial * A ↔
      massCoeff cut μ j ≤ A * massPartition cut μ 0 := by
  have hp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hn := massCoeff_nonneg cut h j
  rw [sigmaMoment_eq cut h j hj,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ h0,mul_assoc,mul_le_mul_iff_right₀ hp]

theorem sigmaMoment_slope_iff (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (cuts : ∀ j, Lattice (n j)) (laws : ∀ j, Measure (GaugeField (n j * 2)))
    [∀ j, IsFiniteMeasure (laws j)]
    (hr : ∀ᶠ j in atTop, ∀ᵐ U ∂laws j, Regular (fermionLinks U) ∧ ∃ k : ℤ,
      latticeIndex (cuts j) (fermionLinks U) = 4*k)
    (hz : ∀ᶠ j in atTop, 0 < massPartition (cuts j) (laws j) 0) :
    (∃ b : ℕ, ∀ᶠ j in atTop,
      let t := (((n j).val:ℝ)^b)⁻¹
      2*t*_root_.deriv (massPartition (cuts j) (laws j)) t ≤ massPartition (cuts j) (laws j) t) ↔
    (∃ (b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ i ≤ 6*(n j).val^4, Even i →
      ‖sigmaMoment (cuts j) (laws j) i‖ ≤
        (i.factorial:ℝ) * (C * ((n j).val:ℝ)^(d+b*i))) := by
  have hreg : ∀ᶠ j in atTop, ∀ᵐ U ∂laws j, Regular (fermionLinks U) :=
    hr.mono fun _ hj => hj.mono fun _ hu => hu.1
  rw [mass_slope_disk_iff n hn cuts laws hreg hz,← mass_disk_iff n hn cuts laws hreg hz,
    mass_growth_iff n hn cuts laws hreg hz]
  constructor
  · rintro ⟨b,d,C,hC,hb⟩
    refine ⟨b,d,C,hC,?_⟩
    filter_upwards [hreg,hz,hb] with j hj hj0 hjb
    exact fun i hi _ => (sigmaMoment_bound_iff _ hj hj0 i hi _).2 (hjb i hi)
  · rintro ⟨b,d,C,hC,hb⟩
    refine ⟨b,d,C,hC,?_⟩
    filter_upwards [hreg,hz,hb,hr] with j hj hj0 hjb hjr
    intro i hi
    rcases Nat.even_or_odd i with he|ho
    · exact (sigmaMoment_bound_iff _ hj hj0 i hi _).1 (hjb i hi he)
    rw [massCoeff_odd _ hjr ho]
    positivity

end
end Paper.Occupied
