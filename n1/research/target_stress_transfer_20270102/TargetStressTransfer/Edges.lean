import TargetStressTransfer.Generator

/-! Sharp upper and lower estimates for the time generator on separated spectral windows. Both estimates include the finite endpoint. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
theorem momentum_le (sp : U.SpectrumIn forwardCone) (μ : Fin 4)
    {E F : ℝ} (p : 0 < E) (q : E ≤ F) {x : H} (h : x ∈ U.low E) :
    ‖momentum U F μ x‖ ≤ E * ‖x‖ := by
  let v : U.smooth := ⟨x,smooth_low U sp h⟩
  apply ge_of_tendsto (show Tendsto (fun s : ℝ => s * ‖x‖) (𝓝[>] E) (𝓝 (E * ‖x‖)) from
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with s ps
  change E < s at ps
  obtain ⟨f,_,a,b,c⟩ := exists_low_cutoff ps
  have t := smear_low_eq_self U isClosed_forwardCone subset_rfl sp h f b
  have e : momentum U F μ x = smear U (mom μ f) x :=
    (on_low U sp μ v (nest U q h)).symm.trans (P_smear U μ f x v t.symm)
  rw [e]
  apply Proof.SymbolBound H U _ isClosed_forwardCone sp
  intro y hy
  rw [symbol_mom,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ys : y ∈ tsupport (symbol f)
  · obtain ⟨r,u,w,z⟩ := c y
    rw [z,Complex.norm_real,Real.norm_of_nonneg u]
    exact (mul_le_of_le_one_right (abs_nonneg _) w).trans
      ((abs_le_of_cone hy μ).trans (le_of_lt (a ys : y 0 < s)))
  rw [image_eq_zero_of_notMem_tsupport ys,norm_zero,mul_zero]
  exact p.le.trans ps.le

theorem momentum_ge (sp : U.SpectrumIn forwardCone)
    {E F : ℝ} (p : 0 < E) {x : H} (h : x ∈ U.low F) (k : band U E x = 0) :
    E * ‖x‖ ≤ ‖momentum U F 0 x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  let v : U.smooth := ⟨x,smooth_low U sp h⟩
  apply le_of_tendsto (show Tendsto (fun s : ℝ => s * ‖x‖) (𝓝[<] E) (𝓝 (E * ‖x‖)) from
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds p)] with s ps hpos
  change s < E at ps
  obtain ⟨f,_,a,b,c⟩ := exists_low_cutoff ps
  have van : smear U f x = 0 := by
    rw [← fix U (Energy.smear_mem_low_of U f a x), ← mul_apply_eq_comp, smear_commutes,
      mul_apply_eq_comp, k, map_zero]
  have lo : s * ‖x‖^2 ≤ (⟪x,momentum U F 0 x⟫_ℂ).re := by
    rw [show momentum U F 0 x = (U.P 0 v : H) from (on_low U sp 0 v h).symm]
    exact Energy.lower U Proof.SymbolBound sp (le_of_lt hpos) v f van c
      (fun y hy u => b.self_of_nhdsSet y ⟨hy, u.le⟩)
  have bound := lo.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rwa [show ‖x‖ * (s * ‖x‖) = s * ‖x‖^2 by ring]

end
end TargetStressTransfer

#print axioms TargetStressTransfer.momentum_le
#print axioms TargetStressTransfer.momentum_ge
