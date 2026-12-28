import XuGap.PolynomialIntegral

/-!
# Taking the large transfer limit of compact-polynomial vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) {m : ℕ} {C : ℝ}

theorem dilation_value {φ : ℝ → ℂ} (hi : Integrable φ) (hu : (∫ t, φ t) = 1)
    {V : ℝ → H} (hv : Continuous V) {C : ℝ} (hb : ∀ t, ‖V t‖ ≤ C) :
    Tendsto (fun n : ℕ => ∫ t, ((2:ℝ)^n • φ (2^n*t)) • V t) atTop (𝓝 (V 0)) := by
  have he (n : ℕ) : (∫ t, ((2:ℝ)^n • φ (2^n*t)) • V t) =
      ∫ t, φ t • V ((2:ℝ)⁻¹^n*t) := by
    rw [← time_change_scale (fun t => φ t • V ((2:ℝ)⁻¹^n*t))
      (by positivity : 0 < (2:ℝ)^n)]
    simp_rw [smul_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
      one_pow,one_mul]
  have hu' : (∫ t, φ t • V 0) = V 0 := by rw [integral_smul_const,hu,one_smul]
  simp_rw [he]
  conv_rhs => rw [← hu']
  refine tendsto_integral_of_dominated_convergence (fun t => ‖φ t‖ * C)
    (fun n => hi.aestronglyMeasurable.smul
      (hv.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (hi.norm.mul_const C) ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  filter_upwards with t
  have ht : Tendsto (fun n : ℕ => (2:ℝ)⁻¹^n*t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).mul_const t
  exact tendsto_const_nhds.smul ((hv.tendsto 0).comp ht)

theorem CoreField.intervalMean_limit (k : ℕ) (v : H) :
    Tendsto (fun n : ℕ => A.intervalMean e k v (timeDilate timeLow (2^n)))
      atTop (𝓝 (A.act (S.sliceInput e k v) : H)) := by
  have hv := dilation_value timeLow.integrable timeLow_mass
    (A.interval_continuous e k v) (A.interval_bound e k v)
  rw [intervalVector,A.atTime_zero] at hv
  simp_rw [intervalMean,fun n : ℕ => timeDilate_apply timeLow (by positivity : 0 < (2:ℝ)^n)]
  exact hv

theorem CoreField.intervalBack_limit (j : ℕ) (u : H) :
    Tendsto (fun n : ℕ => A.intervalBack e j u (timeDilate timeLow (2^n)))
      atTop (𝓝 (A.back (S.sliceInput e j u) : H)) := by
  have hi : Integrable (fun t => conj (timeLow t)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp timeLow.integrable
  have hv := dilation_value hi (by rw [integral_conj,timeLow_mass,map_one])
    (A.reverse.interval_continuous e j u) (A.reverse.interval_bound e j u)
  rw [intervalVector,A.reverse.atTime_zero] at hv
  simp_rw [intervalBack,fun n : ℕ => timeDilate_apply timeLow (by positivity : 0 < (2:ℝ)^n),
    Complex.real_smul,map_mul,Complex.conj_ofReal]
  simp_rw [Complex.real_smul] at hv
  exact hv

#print axioms XuGap.dilation_value
#print axioms XuGap.CoreField.intervalMean_limit
#print axioms XuGap.CoreField.intervalBack_limit

end XuGap
