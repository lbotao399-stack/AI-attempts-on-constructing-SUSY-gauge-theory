import XuGap.ActualOriginalLocalLinearWard
import XuGap.ActualCenteredOriginalProduct
noncomputable section
open Filter Topology Set MeasureTheory Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
variable (F G : Module.End ℂ S.resolution.smooth)
variable (hFG : ∀ u v:S.resolution.smooth,⟪(F u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)

def actualVacuumCenteredSquare := F*G-(↑(‖(G X.fields.vacuum:H)‖^2):ℂ) • 1

include hFG in
theorem actualVacuumCenteredSquare_constant (r:ℝ) (p:Bool)
    (hF : ∀ x:Momentum,S.shiftCore x F∈actualLocalLinearRow X.fields (closedBall x r) p)
    (hG : ∀ x:Momentum,S.shiftCore x G∈actualLocalLinearRow X.fields (closedBall x r) p)
    (f₀ : 𝓢(Momentum,ℂ)) (τ:ℝ) (u v:S.resolution.smooth) (m:ℕ) (C:ℝ)
    (hCont : ∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X F G) v:H)⟫_ℂ))
    (hBound : ∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X F G) v:H)⟫_ℂ‖≤
      C*S.resolution.pieces.p m u*S.resolution.pieces.p m v) :
    ExcludesConstant (spaceSmear f₀ (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X F G) v:H)⟫_ℂ) τ) := by
  let B := actualVacuumCenteredSquare X F G
  let Ω := X.fields.vacuum
  have hCov₁ (x:Momentum) : (S.shiftCore x B Ω:H)=S.move x (B Ω) := by
    have hfix : S.translate (-x) Ω=Ω := Subtype.ext (S.fixed_of_ground X.ground (splitPosition (-x)))
    change S.move x (B (S.translate (-x) Ω))=_
    rw [hfix]
  have hCov (x:Momentum) : (S.shiftCore x B Ω:H)=S.move x (S.shiftCore 0 B Ω) := by
    rw [hCov₁ x,hCov₁ 0,S.move_zero,ContinuousLinearMap.one_apply]
  have hCenter : ⟪(Ω:H),(S.shiftCore 0 B Ω:H)⟫_ℂ=0 := by
    rw [hCov₁ 0,S.move_zero,ContinuousLinearMap.one_apply]
    unfold B actualVacuumCenteredSquare
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Submodule.coe_sub,Submodule.coe_smul,Module.End.one_apply,
      Module.End.mul_apply,inner_sub_right,inner_smul_right]
    have h := congrArg (starRingEnd ℂ) (hFG (G Ω) Ω)
    rw [inner_conj_symm,inner_conj_symm] at h
    have hself (x:H) : ⟪x,x⟫_ℂ=((‖x‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
    rw [h,hself (G Ω:H),hself (Ω:H),X.fields.normalized]
    norm_num [Ω]
  have hFar (a:X.fields.fields univ) (K:Set Momentum) (hK:IsCompact K) :
      ∀ᶠ n:ℕ in atTop,∀ x∈K,Commute (S.shiftCore (spaceRay n+x) B) a.val.act := by
    obtain ⟨i,f,hf,hs,ha⟩ := a.property
    filter_upwards [actualApart_ray_radius r hK hf] with n hn
    intro x hx
    let y:=spaceRay n+x
    let c:=actualParitySign p (X.fields.parity i)
    have hA : a.val.act∈actualLocalLinearRow X.fields (tsupport f) (X.fields.parity i) := by
      apply Submodule.subset_span
      exact ⟨i,f,hf,subset_rfl,rfl,by rw [ha]⟩
    have h₁ := actualLocalLinearRow_pair X.fields (hn x hx) p (X.fields.parity i) (hF y) hA
    have h₂ := actualLocalLinearRow_pair X.fields (hn x hx) p (X.fields.parity i) (hG y) hA
    have hprod : Commute (S.shiftCore y F*S.shiftCore y G) a.val.act := by
      change (S.shiftCore y F*S.shiftCore y G)*a.val.act=a.val.act*(S.shiftCore y F*S.shiftCore y G)
      rw [mul_assoc,h₂,mul_smul_comm,← mul_assoc,h₁,smul_mul_assoc,smul_smul,actualParitySign_sq,one_smul,mul_assoc]
    unfold B actualVacuumCenteredSquare
    rw [actualShiftCore_centeredProduct S]
    exact hprod.sub_left ((Commute.one_left _).smul_left _)
  exact actualCenteredProduct_constant_bound X (fun x=>S.shiftCore x B) hCov hCenter hFar f₀ τ u v m C hCont hBound

#print axioms XuGap.actualVacuumCenteredSquare_constant
end XuGap