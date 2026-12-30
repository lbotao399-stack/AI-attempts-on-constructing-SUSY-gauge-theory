import ActualOriginalCollarConvolution432
noncomputable section
open Paper MeasureTheory Real ActualOriginalCollarScalar432 ActualOriginalCollarConvolution432
namespace ActualOriginalCollarOwner432

theorem bump_le_one (s:ℝ) : expNegInvGlue s ≤ 1 := by
 by_cases h:s≤0
 · simp [expNegInvGlue,h]
 · rw [expNegInvGlue,if_neg h]
   exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_lt (lt_of_not_ge h))))

theorem Bsoft_le_one (u:SU2):Bsoft u≤1:=bump_le_one _

theorem soft_collar_nonneg (u:SU2):0 ≤ softCollar u :=
 integral_nonneg fun _=>mul_nonneg (Bsoft_nonneg _) (Bsoft_nonneg _)

theorem soft_collar_le_one (u:SU2):softCollar u≤1:=by
 have hc:Continuous (fun v:SU2=>Bsoft v*Bsoft (u⁻¹*v)) :=
   Bsoft_cont.mul (Bsoft_cont.comp (continuous_const.mul continuous_id))
 have hi:Integrable (fun v:SU2=>Bsoft v*Bsoft (u⁻¹*v)) Paper.haar :=
   hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 calc
  softCollar u ≤ ∫ _v:SU2,(1:ℝ) ∂Paper.haar := integral_mono hi (integrable_const _) (fun _=>mul_le_one₀ (Bsoft_le_one _) (Bsoft_nonneg _) (Bsoft_le_one _))
  _=1:=by simp

theorem B_soft_same_zero (u:SU2): Bsoft u=0 ↔ B u=0 := by
 unfold Bsoft B
 rw [original_bump_exact]
 exact actual_soft_same_zero _

theorem soft_collar_same_zero (u:SU2):softCollar u=0 ↔ collar u=0 := by
 have hc:Continuous (fun v:SU2=>B v*B (u⁻¹*v)) :=
   B_cont.mul (B_cont.comp (continuous_const.mul continuous_id))
 have hs:Continuous (fun v:SU2=>Bsoft v*Bsoft (u⁻¹*v)) :=
   Bsoft_cont.mul (Bsoft_cont.comp (continuous_const.mul continuous_id))
 have hi:Integrable (fun v:SU2=>B v*B (u⁻¹*v)) Paper.haar :=
   hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have hj:Integrable (fun v:SU2=>Bsoft v*Bsoft (u⁻¹*v)) Paper.haar :=
   hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 unfold softCollar collar
 rw [integral_eq_zero_iff_of_nonneg (fun _=>mul_nonneg (Bsoft_nonneg _) (Bsoft_nonneg _)) hj,
     integral_eq_zero_iff_of_nonneg (fun _=>mul_nonneg (B_nonneg _) (B_nonneg _)) hi]
 exact Filter.eventually_congr (Filter.Eventually.of_forall fun v=>by
   simp only [Pi.zero_apply,mul_eq_zero,B_soft_same_zero])

/-- Literal positive softened cutoff of one actual face meets the existing
ancillary profile modulus criterion, multiplied by its remaining bounded
factors. This does not change any frozen energy row or normalized sea. -/
theorem soft_face_factor_bound (u:SU2) (z:ℂ)(hz:‖z‖≤1):
    ‖(softCollar u:ℂ)*z‖≤1:=by
 rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (soft_collar_nonneg u)]
 exact mul_le_one₀ (soft_collar_le_one u) (norm_nonneg _) hz

#print axioms soft_collar_le_one
#print axioms soft_collar_same_zero
#print axioms soft_face_factor_bound
end ActualOriginalCollarOwner432
