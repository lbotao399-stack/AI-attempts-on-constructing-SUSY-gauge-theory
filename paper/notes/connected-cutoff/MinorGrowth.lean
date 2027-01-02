import MinorLaw

/-! # A single partition ratio controls every fixed-length mixed column -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {k : ℕ} {m : ℝ}

private theorem row_mass_bound {R : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (u : Field) (Z : Matrix Field Field ℂ) (hz : (∑ a, ‖Z u a‖) ≤ R) :
    (∑ a, ‖Z u a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) ≤ 12 * m⁻¹ * R := by
  have h : 6*((Real.sqrt m)⁻¹)^2 + 6 ≤ 12 * m⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hm.le]
    linarith only [one_le_inv₀ hm |>.mpr hm1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ((minorFieldFactor_le _ a).trans h) (norm_nonneg _)

theorem mass_row_product (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    {b c : ℕ} {A : ℝ} (ha : 0 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (hb : m⁻¹ ≤ (N.val:ℝ)^b) (hz : ∀ i, (∑ a, ‖Z (l i) a‖) ≤ A * (N.val:ℝ)^c) :
    (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) ≤
      (12*A)^k * (N.val:ℝ)^((b+c)*k) := by
  have hrow (i : Fin k) :
      (∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) ≤
        (12*A) * (N.val:ℝ)^(b+c) := by
    refine (row_mass_bound hm hm1 _ _ (hz i)).trans ?_
    rw [pow_add]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 12)) (by positivity : 0 ≤ A * (N.val:ℝ)^c)).trans_eq ?_
    ring
  have hprod : (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) ≤
      ((12*A) * (N.val:ℝ)^(b+c))^k := by
    have hp := Finset.prod_le_prod (s:=Finset.univ)
      (fun i _ => Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg (Z (l i) a))
        (minorFieldFactor_nonneg (by positivity : 0 ≤ (Real.sqrt m)⁻¹) a))) (fun i _ => hrow i)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hp
  rw [mul_pow,← pow_mul] at hprod
  exact hprod

theorem mass_moment_power (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (h0 : 0 < massPartition cut μ 0)
    (hm : 0 < m) (hm1 : m ≤ 1) (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    {b c d : ℕ} {A C : ℝ} (ha : 0 ≤ A)
    (hb : m⁻¹ ≤ (N.val:ℝ)^b) (hz : ∀ i, (∑ a, ‖Z (l i) a‖) ≤ A * (N.val:ℝ)^c)
    (hv : massPartition cut μ m / massPartition cut μ 0 ≤ C * (N.val:ℝ)^d) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) / massPartition cut μ 0 ≤
      ((12 * A)^k * C) * (N.val:ℝ)^((b+c)*k+d) := by
  have hy : 0 ≤ massPartition cut μ m := integral_nonneg fun _ => norm_nonneg _
  have hprod := mass_row_product l Z ha hm hm1 hb hz
  refine (div_le_div_of_nonneg_right (mass_moment cut h hm hm1 x l Z) h0.le).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul hprod hv (div_nonneg hy h0.le) (by positivity)).trans_eq ?_
  rw [pow_add _ ((b+c)*k) d]
  ring

end
end Paper.Occupied
