import HeldChart.Substitution

/-! One protected real Gaussian block has three coordinates. The factor relative to Lebesgue measure is the full probability Haar density times the cube of the comparison coupling. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {g : ℝ} (hg : 0 < g) (a : Fin 3 → ℝ) (V : SU2)

include hg in
theorem affine_image {S : Set (Fin 3 → ℝ)} (hs : MeasurableSet S)
    (p : ∀ z ∈ S, admissible (a+g • z)) :
    gaugeHaar ((fun z => link (a+g • z) * V) '' S) =
      ∫⁻ z in S, ENNReal.ofReal (g^3 * density (a+g • z)) := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => a+g • z
  have mf : Continuous f := by unfold f; fun_prop
  have inj : InjOn f S :=
    fun _ _ _ _ e => (smul_right_injective _ hg.ne') (add_left_cancel e)
  have m := hs.image_of_continuousOn_injOn mf.continuousOn inj
  have protect : ∀ x ∈ f '' S, admissible x := by
    rintro _ ⟨z,hz,rfl⟩
    exact p z hz
  have d (z : Fin 3 → ℝ) : HasFDerivAt f (g • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul g).const_add a
  have det : (g • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).det = g^3 := by
    change LinearMap.det (g • (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) = _
    rw [LinearMap.det_smul,LinearMap.det_id,Module.finrank_pi,Fintype.card_fin,mul_one]
  have eq : (fun z => link (a+g • z) * V) '' S = (fun U => U * V) '' (link '' (f '' S)) := by
    rw [Set.image_image, Set.image_image]
  rw [eq,right_image _ (image_measurable protect m),haar_image protect m,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
       (fun z _ => (d z).hasFDerivWithinAt) inj,det,abs_of_pos (pow_pos hg 3)]
  simp only [f, ENNReal.ofReal_mul (pow_pos hg 3).le]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.affine_image
