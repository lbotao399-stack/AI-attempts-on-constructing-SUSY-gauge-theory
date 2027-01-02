import ChargeSlope
import ChargeTranslate

/-! # Spatial variation from weak temperedness and exact covariance

In the norm estimate the testing vector is itself the difference of two
smeared currents. It belongs to the physical domain, so it is valid in
the *weak* regularity statement of the target theory.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper
open Filter LineDeriv Occupied
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory}

theorem charge_variation (J : 𝓢(Space,ℂ) →ₗ[ℂ] T.domain)
    (hJ : ∀ ψ : T.domain, Continuous (fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ))
    (hU : ∀ a f, T.poincare a 1 (J f) = J (chargeShift a f))
    (f : 𝓢(Space,ℂ)) (a : Space) :
    ‖T.poincare a 1 (J f) - (J f:T.H)‖ ≤ ‖(J (∂_{-a} f):T.H)‖ := by
  have htr (v : Space) (g : 𝓢(Space,ℂ)) : orbitTranslate v g = chargeShift (-v) g := by
    ext x
    simp [orbitTranslate_apply,chargeShift]
  let ψ : T.domain := J (orbitTranslate (-a) f) - J f
  let F (s : ℝ) := ⟪(ψ:T.H),(J (orbitTranslate (s • -a) f):T.H)⟫_ℂ
  let F' (s : ℝ) := ⟪(ψ:T.H),(J (orbitTranslate (s • -a) (∂_{-a} f)):T.H)⟫_ℂ
  have hd (t : ℝ) : HasDerivAt F (F' t) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (((hJ ψ).tendsto _).comp (charge_translate_slope f (-a) t)).congr'
      (Eventually.of_forall ?_)
    intro s
    dsimp only [Function.comp_apply,F]
    simp only [J.map_smul_of_tower,map_sub,Submodule.coe_smul_of_tower,Submodule.coe_sub,
      inner_smul_right_eq_smul,inner_sub_right]
  have hb (t : ℝ) : ‖F' t‖ ≤ ‖(ψ:T.H)‖ * ‖(J (∂_{-a} f):T.H)‖ := by
    unfold F'
    refine (norm_inner_le_norm _ _).trans ?_
    rw [htr,← hU,LinearIsometryEquiv.norm_map]
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s)
  have h0 : orbitTranslate 0 f = f := SchwartzMap.ext fun x => by
    rw [orbitTranslate_apply,add_zero]
  unfold F at he
  rw [one_smul,zero_smul,h0,← inner_sub_right] at he
  change ‖⟪(ψ:T.H),(ψ:T.H)⟫_ℂ‖ ≤ _ at he
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    sq] at he
  rw [hU,← neg_neg a,← htr,neg_neg]
  change ‖(ψ:T.H)‖ ≤ _
  rcases (norm_nonneg (ψ:T.H)).eq_or_lt with hz|hz
  · exact hz.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left he hz

end
end Paper
