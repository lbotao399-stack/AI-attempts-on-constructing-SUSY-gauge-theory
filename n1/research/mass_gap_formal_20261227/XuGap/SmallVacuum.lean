import XuGap.SmallGrowth

/-!
# All fixed-energy vacuum columns for the same rescaled point field
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D P : ℝ → H →L[ℂ] H} {Ω : H} {C : ℝ}

def scaledField (D : ℝ → H →L[ℂ] H) (E : LiftEnergy) (j : ℕ) :=
  (E.val^5)⁻¹ • D ((1+(j:ℝ))*E.val)

theorem scaledField_zero (D : ℝ → H →L[ℂ] H) (E : LiftEnergy) :
    scaledField D E 0 = (E.val^5)⁻¹ • D E.val := by simp [scaledField]

theorem scaledField_norm (D : ℝ → H →L[ℂ] H) (E : LiftEnergy) (j : ℕ) :
    ‖scaledField D E j‖ = ‖D ((1+(j:ℝ))*E.val)‖ / E.val^5 := by
  have he := E.property.1
  rw [scaledField,norm_smul (E.val^5)⁻¹ (D _),Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem scaledField_poly (hc : 0 ≤ C)
    (low : ∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖D E‖ ≤ C * E^5)
    (band : ∀ E : ℝ, 0 < E → P E * D E * P E = D E)
    (growth : ∃ (B : ℝ) (m : ℕ), 0 ≤ B ∧ ∀ E : ℝ, 0 < E → ‖D E‖ ≤ B * (1+E)^m) :
    ∃ (L : ℝ) (n : ℕ), 0 ≤ L ∧ ∀ E : LiftEnergy, LiftGrowth (P E.val) (scaledField D E) n L := by
  obtain ⟨B,m,hb,hu⟩ := growth
  refine ⟨C + 8^5 * B * 2^m,5+m,by positivity,fun E => ⟨by positivity,?_,?_⟩⟩
  · rw [scaledField_zero,mul_smul_comm,smul_mul_assoc,band _ E.property.1]
  intro j
  have h : 0 < (1+(j:ℝ))*E.val := mul_pos (by positivity) E.property.1
  rw [scaledField_norm]
  exact fifth_growth hc hb E (le_add_of_nonneg_right (by positivity)) (low _ h) (hu _ h)

variable [CompleteSpace H]

theorem scaledField_star (hd : ∀ E : ℝ, 0 < E → IsSelfAdjoint (D E))
    (E : LiftEnergy) (j : ℕ) : star (scaledField D E j) = scaledField D E j := by
  have h : 0 < (1+(j:ℝ))*E.val := mul_pos (by positivity) E.property.1
  unfold scaledField
  rw [star_smul,star_trivial,show star (D _) = D _ from hd _ h]

theorem scaledField_strict (hd : ∀ E : ℝ, 0 < E → IsSelfAdjoint (D E))
    (hv : Tendsto (fun E => ‖D E Ω‖ / E^5) (𝓝[>] 0) (𝓝 0)) (j : ℕ) :
    Tendsto (fun E : LiftEnergy => ‖star (scaledField D E j) Ω‖) approachZero (𝓝 0) := by
  let K := 1+(j:ℝ)
  have hk : 0 < K := by unfold K; positivity
  have a := (hv.comp (scale_tendsto hk)).const_mul (K^5)
  rw [mul_zero] at a
  refine a.congr fun E => ?_
  have he := E.property.1
  rw [scaledField_star hd,scaledField,ContinuousLinearMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  change K^5 * (‖D (K*E.val) Ω‖ / (K*E.val)^5) = _ * ‖D (K*E.val) Ω‖
  rw [mul_pow]
  field_simp
  ring

#print axioms XuGap.scaledField_zero
#print axioms XuGap.scaledField_norm
#print axioms XuGap.scaledField_poly
#print axioms XuGap.scaledField_star
#print axioms XuGap.scaledField_strict

end XuGap
