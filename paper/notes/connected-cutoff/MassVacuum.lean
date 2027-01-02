import MassLaw

/-! # The integrated mass polynomial and its complex continuation -/
namespace Paper.Occupied
open Polynomial MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

def massVacuum (μ : Measure (GaugeField (N*2))) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (6*N.val^4+1), C (massCoeff cut μ j) * X^j

theorem massVacuum_degree (μ : Measure (GaugeField (N*2))) :
    (massVacuum cut μ).natDegree ≤ 6*N.val^4 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

omit [IsFiniteMeasure μ] in
theorem massVacuum_nonneg (j : ℕ) : 0 ≤ (massVacuum cut μ).coeff j := by
  rw [massVacuum,finsetSum_coeff]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_C_mul_X_pow]
  exact ite_nonneg (massCoeff_nonneg cut h i) le_rfl

theorem massVacuum_eval {m : ℝ} (hm : 0 ≤ m) :
    (massVacuum cut μ).eval m = massPartition cut μ m := by
  rw [mass_partition_expansion cut h hm,massVacuum]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem massVacuum_integral (z : ℂ) :
    (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z =
      ∫ U, (massPoly cut (fermionLinks U)).eval₂ (algebraMap ℝ ℂ) z ∂μ := by
  let f := fun i (U : GaugeField (N*2)) =>
    ((massPoly cut (fermionLinks U)).coeff i : ℂ) * z^i
  let s := Finset.range (6*N.val^4+1)
  have hi (i : ℕ) : Integrable (f i) μ :=
    (massCoeff_integrable cut h i).ofReal.mul_const _
  have hc : (∫ U, (massPoly cut (fermionLinks U)).eval₂ (algebraMap ℝ ℂ) z ∂μ) =
      ∫ U, ∑ i ∈ s, f i U ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with U hu
    exact eval₂_eq_sum_range' (algebraMap ℝ ℂ)
      (Nat.lt_succ_of_le (mass_degree cut _ hu (massPoly_eval cut _))) z
  rw [hc,integral_finsetSum s (fun i _ => hi i),massVacuum,eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  unfold f
  rw [integral_mul_const,integral_complex_ofReal]
  rfl

end
end Paper.Occupied
