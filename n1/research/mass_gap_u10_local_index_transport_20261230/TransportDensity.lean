import XuGap.TransportGaussian

/-! Pull the tilted Lebesgue product back to the normalized Gaussian. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Real
variable {ι : Type*} [Fintype ι]

def density (z : ι → ℝ) := normalProduct (fun _ => 0) z

def gaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (density z))

def tilt (d z : ι → ℝ) := exp (∑ i, d i * z i ^ 2 / 2)

theorem density_pos (z : ι → ℝ) : 0 < density z := by
  apply Finset.prod_pos
  intro i _
  unfold normalTilt
  positivity

theorem density_measurable :
    Measurable (fun z : ι → ℝ => ENNReal.ofReal (density z)) := by
  unfold density normalProduct normalTilt
  fun_prop

theorem tilt_measurable (d : ι → ℝ) : Measurable (tilt d) := by
  unfold tilt
  fun_prop

theorem tilt_density (d z : ι → ℝ) :
    (ENNReal.ofReal (density z)).toReal • tilt d z = normalProduct d z := by
  rw [ENNReal.toReal_ofReal (density_pos _).le,smul_eq_mul]
  unfold density normalProduct tilt
  rw [Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [normalTilt,zero_mul,zero_div,Real.exp_zero,one_mul]
  ring

theorem tilt_int (d : ι → ℝ) (hd : ∀ i, d i < 1) :
    Integrable (tilt d) (gaussian ι) := by
  unfold gaussian
  rw [integrable_withDensity_iff_integrable_smul' density_measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [tilt_density] using product_finite d hd

theorem tilt_integral (d : ι → ℝ) (hd : ∀ i, d i ≤ 61/62) :
    (∫ z, tilt d z ∂gaussian ι) ≤ (√62)^(Fintype.card ι) := by
  unfold gaussian
  rw [integral_withDensity_eq_integral_toReal_smul density_measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [tilt_density] using margin_integral d hd

#print axioms XuGap.LocalIndex.density
#print axioms XuGap.LocalIndex.gaussian
#print axioms XuGap.LocalIndex.tilt
#print axioms XuGap.LocalIndex.density_pos
#print axioms XuGap.LocalIndex.density_measurable
#print axioms XuGap.LocalIndex.tilt_measurable
#print axioms XuGap.LocalIndex.tilt_density
#print axioms XuGap.LocalIndex.tilt_int
#print axioms XuGap.LocalIndex.tilt_integral

end XuGap.LocalIndex
end
