import XuGap.ActualTimeBandUndo
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem actualFixedTransferTime_undo {K:ℝ} (hK:0<K):
    ∃ b:ContDiffBump (0:ℝ),∀ (S:JointSpectrum H) (E:ℝ) (_he:0≤E) (u:Momentum)
      (Y:H→L[ℂ] H) (f:𝓢(Momentum,ℂ)) (τ:ℝ),
      (∀ k:Momentum,f (τ⁻¹ • k)≠0→|⟪u,k⟫_ℝ|≤K)→
      ‖shellRead f τ (S.moving Y E 1)‖≤
        2*‖timeAverage b (actualTimeBand S E u) (shellRead f τ (S.moving Y E 1))‖:=by
  obtain ⟨b,hb⟩:=actualTimeBand_transfer_remove (H:=H) hK
  refine ⟨b,fun S E he u Y f τ hs=>?_⟩
  obtain ⟨grid⟩:=band_grid he
  let T:TransferBand E (S.moving Y E 1):={
    waves:=grid.waves S Y 1
    size:=by simpa only [one_mul] using grid.radius S Y he (by norm_num:0≤(1:ℝ))
    M:=‖Y‖
    bounded:=grid.contract S Y 1
    limit:=fun x=>by
      simp_rw [grid.expand,S.moving_eq]
      exact ((grid.limit S _).mul_const Y).mul (grid.limit S _)
    shift:=fun x=>S.transport x
    norm:=S.transport_norm
    cov:=fun x y=>by rw [JointSpectrum.moving,JointSpectrum.moving,one_smul,one_smul,S.transport_add] }
  have hShift:∀ x B,T.shift x B=S.transport x B:=by intro x B;rfl
  exact hb S E he u Y f τ T hShift (Eventually.of_forall fun n i _ _ hf=>hs _ hf)

#print axioms XuGap.actualFixedTransferTime_undo
end XuGap
