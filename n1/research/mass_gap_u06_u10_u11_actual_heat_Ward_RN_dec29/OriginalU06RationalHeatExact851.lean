import XuGap.OriginalU06RationalHeatFamily851
import XuGap.OriginalU06HeatRestore851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
 (B D:ℚ→H→L[ℂ]H)
 (hB:∀ r t:ℚ,0<r → r≤t →
   B t=originalU06HeatOp851 S ((t:ℝ)-(r:ℝ))*B r*originalU06HeatOp851 S ((t:ℝ)-(r:ℝ)))
 (hD:∀ r t:ℚ,0<r → r≤t →
   D t=originalU06HeatOp851 S ((t:ℝ)-(r:ℝ))*D r*originalU06HeatOp851 S ((t:ℝ)-(r:ℝ)))

theorem originalU06HeatOp_zero851:originalU06HeatOp851 S 0=1 := by
  unfold originalU06HeatOp851
  rw [show originalWordHeatSymbol851 0=(fun _:FourMomentum=>(1:ℂ)) from funext fun p=>by
    simp [originalWordHeatSymbol851]]
  exact S.one

include hB in
theorem originalU06RationalHeat_exact851 (r:ℚ) (hr:0<r):
    originalU06RationalHeat851 S B (r:ℝ)=B r := by
  rw [originalU06RationalHeat_read851 S B hB (by exact_mod_cast hr) r hr le_rfl,
    sub_self,originalU06HeatOp_zero851,one_mul,mul_one]

include hB hD in
theorem originalU06RationalHeat_adjoint851 (hAdj:∀ r:ℚ,0<r→∀ u v:H,
    ⟪u,D r v⟫_ℂ=conj ⟪v,B r u⟫_ℂ) {s:ℝ} (hs:0<s) (u v:H):
    ⟪u,originalU06RationalHeat851 S D s v⟫_ℂ=
      conj ⟪v,originalU06RationalHeat851 S B s u⟫_ℂ := by
  let r:=originalU06RatHeatTime851 s hs
  have hr:=originalU06RatHeatTime_spec851 s hs
  have hr0:0<r:=by exact_mod_cast (show (0:ℝ)<(r:ℝ) by unfold r;linarith [hr.1])
  have hrs:(r:ℝ)≤s:=hr.2.le
  rw [originalU06RationalHeat_read851 S D hD hs r hr0 hrs,
    originalU06RationalHeat_read851 S B hB hs r hr0 hrs]
  simp only [ContinuousLinearMap.mul_apply,originalU06HeatOp851]
  rw [←originalU06Heat_self851 (S:=S) (sub_nonneg.mpr hrs),
    ←originalU06Heat_self851 (S:=S) (sub_nonneg.mpr hrs)]
  exact hAdj r hr0 _ _

#print axioms originalU06RationalHeat_exact851
#print axioms originalU06RationalHeat_adjoint851
end
end XuGap.NativeSchwartz
