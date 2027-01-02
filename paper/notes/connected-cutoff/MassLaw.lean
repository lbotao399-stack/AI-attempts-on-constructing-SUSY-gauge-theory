import MassPositive
import MassEvaluation
import MinorLaw

/-! # Mass coefficients of the same gauge integral

No smoothness of the gauge density and no spectral lower bound on the
massless overlap are required. The coefficient is integrated before any
division by the zero-mass partition function.
-/
namespace Paper.Occupied
open Polynomial MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

/-- The coefficient of the real, oriented, normalized gluino integral. -/
def massPoly (U : GaugeField N) : Polynomial ℝ := (mass_polynomial cut U).choose

theorem massPoly_eval (U : GaugeField N) (m : ℝ) :
    (massPoly cut U).eval m = (gluinoIntegral cut U m 0).re :=
  (mass_polynomial cut U).choose_spec.2 m

theorem massPoly_nonneg (U : GaugeField N) (h : Regular U) (j : ℕ) :
    0 ≤ (massPoly cut U).coeff j :=
  mass_coeff_nonneg cut U h (mass_polynomial cut U).choose_spec.1 (massPoly_eval cut U) j

theorem massPoly_norm (U : GaugeField N) (h : Regular U) {m : ℝ} (hm : 0 ≤ m) :
    ‖gluinoIntegral cut U m 0‖ = (massPoly cut U).eval m := by
  have he : Complex.ofReal ((massPoly cut U).eval m) = gluinoIntegral cut U m 0 := by
    rw [massPoly_eval,Complex.conj_eq_iff_re.mp (gluino_real cut U h m)]
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (massPoly_nonneg cut U h j) (pow_nonneg hm j)

def massCoeff (μ : Measure (GaugeField (N*2))) (j : ℕ) : ℝ :=
  ∫ U, (massPoly cut (fermionLinks U)).coeff j ∂μ

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

omit [IsFiniteMeasure μ] in
theorem massCoeff_nonneg (j : ℕ) : 0 ≤ massCoeff cut μ j :=
  integral_nonneg_of_ae (h.mono fun U hu => massPoly_nonneg cut (fermionLinks U) hu j)

theorem massCoeff_integrable (j : ℕ) :
    Integrable (fun U => (massPoly cut (fermionLinks U)).coeff j) μ := by
  refine mass_coeff_integrable (fun U => massPoly cut (fermionLinks U))
    (D:=6*(N:ℕ)^4) ?_ ?_ j
  · exact h.mono fun U hu => mass_degree cut _ hu (massPoly_eval cut _)
  intro t
  simp only [massPoly_eval]
  exact (gluino_mass_integrable cut h t).re

theorem mass_partition_expansion {m : ℝ} (hm : 0 ≤ m) :
    massPartition cut μ m =
      ∑ j ∈ Finset.range (6*(N:ℕ)^4+1), massCoeff cut μ j * m^j := by
  unfold massPartition massCoeff
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (massCoeff_integrable cut h i).mul_const (m^i))]
  apply integral_congr_ae
  filter_upwards [h] with U hu
  rw [massPoly_norm cut _ hu hm]
  exact eval_eq_sum_range' (Nat.lt_succ_of_le (mass_degree cut _ hu (massPoly_eval cut _))) m

omit [IsFiniteMeasure μ] in
theorem mass_partition_zero : massPartition cut μ 0 = massCoeff cut μ 0 := by
  apply integral_congr_ae
  filter_upwards [h] with U hu
  rw [massPoly_norm cut _ hu le_rfl,coeff_zero_eq_eval_zero]

theorem massCoeff_sum :
    (∑ j ∈ Finset.range (6*(N:ℕ)^4+1), massCoeff cut μ j) = μ.real Set.univ := by
  have he := mass_partition_expansion cut h (show (0:ℝ) ≤ 1 from zero_le_one)
  simp only [one_pow,mul_one] at he
  rw [← he,massPartition]
  simp only [gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne,norm_one,
    integral_const,smul_eq_mul]

end
end Paper.Occupied
