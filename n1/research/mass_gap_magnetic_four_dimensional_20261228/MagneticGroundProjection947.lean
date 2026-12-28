import XuGap.MagneticSectionHilbert947
namespace XuGap.MagneticGroundProjection947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open XuGap.MagneticSectionHilbert947

def groundNormSq (m:ℕ) : ℝ := Real.sqrt (Real.pi/(2*Real.pi*(m:ℝ)))

theorem groundNormSq_pos (m:ℕ) (hm:0 < m) : 0<groundNormSq m := by
  unfold groundNormSq
  exact Real.sqrt_pos.mpr (by positivity)

theorem ground_self_inner (m:ℕ) (hm:0 < m) (r:Fin m) :
    ⟪magLinear m (groundSection m hm r),magLinear m (groundSection m hm r)⟫_ℂ =
      (groundNormSq m:ℂ) := by
  rw [groundSection_inner_overlap m hm]
  have he (t:ℝ) :
    residue m (groundSection m hm r) r (t+(r.val:ℝ)/(m:ℝ)) =
      Real.exp (-(Real.pi*(m:ℝ))*t^2) • (1:ℂ) := by
    rw [groundSection_residue m hm,add_sub_cancel_right,if_pos rfl]
  simp_rw [he,smul_smul,←Real.exp_add]
  have he' (t:ℝ) : -(Real.pi*(m:ℝ))*t^2+-(Real.pi*(m:ℝ))*t^2 =
      -(2*Real.pi*(m:ℝ))*t^2 := by ring
  simp_rw [he',Complex.real_smul,mul_one]
  rw [integral_complex_ofReal,integral_gaussian]
  rfl

def groundUnit (m:ℕ) (hm:0 < m) (r:Fin m) : MagH :=
  (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ) • magLinear m (groundSection m hm r)

theorem groundUnit_orthonormal (m:ℕ) (hm:0 < m) : Orthonormal ℂ (groundUnit m hm) := by
  rw [orthonormal_iff_ite]
  intro r q
  unfold groundUnit
  rw [inner_smul_left,inner_smul_right]
  by_cases h:r=q
  · subst q
    rw [if_pos rfl,ground_self_inner]
    change star (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ) *
      ((((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)*(groundNormSq m:ℂ))=1
    rw [Complex.star_def,Complex.conj_ofReal]
    have hpos := groundNormSq_pos m hm
    have hn : Real.sqrt (groundNormSq m) ≠0 := (Real.sqrt_pos.mpr hpos).ne'
    have he : (Real.sqrt (groundNormSq m))^2=groundNormSq m := Real.sq_sqrt hpos.le
    norm_cast
    field_simp
  · rw [if_neg h,groundSection_cross_zero m hm h,mul_zero,mul_zero]

/-- The exact projection as a continuous magnetic section, using the actual
rectangle inner products. No inverse sampled gauge weight or approximation. -/
def groundProjection (m:ℕ) (hm:0 < m) (u:sectionSpace m) : sectionSpace m :=
  ∑ r:Fin m, (⟪magLinear m (groundSection m hm r),magLinear m u⟫_ℂ /
    (groundNormSq m:ℂ)) • groundSection m hm r

theorem groundProjection_orth (m:ℕ) (hm:0 < m) (u:sectionSpace m) (q:Fin m) :
    ⟪magLinear m (groundSection m hm q),magLinear m (u-groundProjection m hm u)⟫_ℂ=0 := by
  classical
  rw [map_sub,inner_sub_right]
  unfold groundProjection
  rw [map_sum,inner_sum]
  simp only [map_smul,inner_smul_right]
  have hn : (groundNormSq m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (groundNormSq_pos m hm).ne'
  have hz (r:Fin m) (hr:r≠q) :
      (⟪magLinear m (groundSection m hm r),magLinear m u⟫_ℂ/(groundNormSq m:ℂ)) *
        ⟪magLinear m (groundSection m hm q),magLinear m (groundSection m hm r)⟫_ℂ=0 := by
    rw [groundSection_cross_zero m hm (Ne.symm hr),mul_zero]
  rw [Finset.sum_eq_single q (fun r _ hr=>hz r hr) (by simp),ground_self_inner m hm,
    div_mul_cancel₀ _ hn,sub_self]

/-- Exact original Gaussian overlap condition in the two-plane floor is
paid by the physical finite ground projection. -/
theorem projected_residue_orth (m:ℕ) (hm:0 < m) (u:sectionSpace m) (q:Fin m) :
    ∫ t:ℝ, Real.exp (-(Real.pi*(m:ℝ))*t^2) •
      residue m (u-groundProjection m hm u) q (t+(q.val:ℝ)/(m:ℝ))=0 := by
  rw [←groundSection_inner_overlap]
  exact groundProjection_orth m hm u q

end
end XuGap.MagneticGroundProjection947
#print axioms XuGap.MagneticGroundProjection947.groundNormSq_pos
#print axioms XuGap.MagneticGroundProjection947.ground_self_inner
#print axioms XuGap.MagneticGroundProjection947.groundUnit_orthonormal
#print axioms XuGap.MagneticGroundProjection947.groundProjection_orth
#print axioms XuGap.MagneticGroundProjection947.projected_residue_orth
