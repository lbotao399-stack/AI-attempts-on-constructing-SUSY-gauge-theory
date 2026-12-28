import XuGap.ActualOriginalFieldPBound
import XuGap.ActualOriginalTranslationP
import XuGap.ActualVacuumCenteredSquareConstant
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
variable (G : Module.End ℂ S.resolution.smooth) (m:ℕ) (C:ℝ) (hC:0≤C)
variable (hG:∀ v:S.resolution.smooth,‖(G v:H)‖≤C*S.resolution.pieces.p m v)

include hG in
omit [CompleteSpace H] in
theorem actualOriginalFieldOrbit_cont (v:S.resolution.smooth) :
    Continuous (fun x:Momentum=>(G (S.translate x v):H)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h := (actualOriginalTranslation_p_cont S m v x₀).const_mul C
  rw [mul_zero] at h
  apply squeeze_zero (fun x=>norm_nonneg _) (fun x=>?_ ) h
  rw [← Submodule.coe_sub,← map_sub]
  exact hG _

variable {ι L : Type*} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
variable (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (Fs Gs : ℕ→Module.End ℂ S.resolution.smooth) (HG : OriginalRowModel S e hp Gs)
variable (hFG : ∀ i (u v:S.resolution.smooth),⟪(Fs i u:H),(v:H)⟫_ℂ=⟪(u:H),(Gs i v:H)⟫_ℂ)

include hFG in
theorem actualOriginalSquare_matrix (i:ℕ) (x:Momentum) (u v:S.resolution.smooth) :
    ⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (Fs i) (Gs i)) v:H)⟫_ℂ =
      ⟪(Gs i (S.translate (-x) u):H),(Gs i (S.translate (-x) v):H)⟫_ℂ -
      (↑(‖(Gs i X.fields.vacuum:H)‖^2):ℂ)*⟪(u:H),(v:H)⟫_ℂ := by
  unfold actualVacuumCenteredSquare
  rw [actualShiftCore_centeredProduct S]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Submodule.coe_sub,Submodule.coe_smul,
    Module.End.one_apply,Module.End.mul_apply,inner_sub_right,inner_smul_right]
  congr 1
  change ⟪(u:H),S.move x (Fs i (S.translate (-x) (S.shiftCore x (Gs i) v)):H)⟫_ℂ=_
  have h₁ : S.translate (-x) (S.shiftCore x (Gs i) v)=Gs i (S.translate (-x) v) := by
    change S.moveCore (-x) ((S.moveCore x*(Gs i)*S.moveCore (-x)) v)=_
    rw [← Module.End.mul_apply,← mul_assoc,← mul_assoc,← actualMoveCore_add S,neg_add_cancel,actualMoveCore_zero]
    simp
    rfl
  rw [h₁]
  have h₂ := S.move_inner (-x) (u:H) (Fs i (Gs i (S.translate (-x) v)):H)
  rw [neg_neg] at h₂
  rw [← h₂]
  have h := congrArg (starRingEnd ℂ) (hFG i (Gs i (S.translate (-x) v)) (S.translate (-x) u))
  rw [inner_conj_symm,inner_conj_symm] at h
  exact h

include hFG HG hp in
theorem actualOriginalSquare_graph_fromRows (i:ℕ) :
    ∃ (m:ℕ) (C:ℝ),
      (∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (Fs i) (Gs i)) v:H)⟫_ℂ)) ∧
      (∀ x (u v:S.resolution.smooth),‖⟪(u:H),(S.shiftCore x (actualVacuumCenteredSquare X (Fs i) (Gs i)) v:H)⟫_ℂ‖≤
        C*S.resolution.pieces.p m u*S.resolution.pieces.p m v) := by
  have hGF (j:ℕ) (u v:S.resolution.smooth) : ⟪(Gs j u:H),(v:H)⟫_ℂ=⟪(u:H),(Fs j v:H)⟫_ℂ := by
    have h:=congrArg (starRingEnd ℂ) (hFG j v u)
    rw [inner_conj_symm,inner_conj_symm] at h
    exact h.symm
  obtain ⟨D,hD,hB⟩ := actualOriginalField_p_bound S e hp Gs Fs hGF HG i
  let m:=HG.degree+3
  let c:=‖(Gs i X.fields.vacuum:H)‖^2
  refine ⟨m,D^2+4*c,?_,?_⟩
  · intro u v
    simp_rw [actualOriginalSquare_matrix S X Fs Gs hFG i]
    have hu := (actualOriginalFieldOrbit_cont S (Gs i) m D hB u).comp continuous_neg
    have hv := (actualOriginalFieldOrbit_cont S (Gs i) m D hB v).comp continuous_neg
    exact (hu.inner hv).sub continuous_const
  · intro x u v
    rw [actualOriginalSquare_matrix S X Fs Gs hFG i]
    have hu := hB (S.translate (-x) u)
    have hv := hB (S.translate (-x) v)
    rw [actualOriginalTranslation_p S] at hu hv
    have hh₁ : ‖(u:H)‖≤2*S.resolution.pieces.p m u :=
      (S.resolution.norm_bound u).trans (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (by unfold m;omega) u) (by norm_num))
    have hh₂ : ‖(v:H)‖≤2*S.resolution.pieces.p m v :=
      (S.resolution.norm_bound v).trans (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (by unfold m;omega) v) (by norm_num))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := (norm_inner_le_norm (𝕜:=ℂ) (Gs i (S.translate (-x) u):H) (Gs i (S.translate (-x) v):H)).trans
      (mul_le_mul hu hv (norm_nonneg _) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜:=ℂ) (u:H) (v:H)).trans
      (mul_le_mul hh₁ hh₂ (norm_nonneg _) (by positivity))) (sq_nonneg ‖(Gs i X.fields.vacuum:H)‖)
    exact (add_le_add h1 h2).trans_eq (by unfold c;ring)

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalFieldOrbit_cont
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalSquare_matrix
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalSquare_graph_fromRows
end ActualUltraPreHilbert
end XuGap