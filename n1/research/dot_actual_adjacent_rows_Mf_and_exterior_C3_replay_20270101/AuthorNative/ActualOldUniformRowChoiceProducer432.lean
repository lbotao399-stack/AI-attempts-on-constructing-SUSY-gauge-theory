import ActualOldEllRealityJDual432

/-! Literal shared stage choice for the two neighboring ordinary
positive-row transforms. A stage is stored once and reused as
output of the preceding transform and input of the next. Choice
is numerical before L; no measured covariance or projector refit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualOldHistStageCd432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  min (actualOldHistUniformMetricLower432 J κmin)
      (actualOldHistUniformModifiedInvUpper432 J κmin σ)⁻¹/4

def actualOldHistStageRootBounds432 (J:ℕ)(κmin σ:ℝ):ActualRootBounds where
  lower:=actualOldHistStageCd432 J κmin σ
  upper:=1+(actualOldHistUniformModifiedInvLower432 J κmin)⁻¹+
    actualOldHistStageCd432 J κmin σ

theorem actualOldHistStageCdPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):0<actualOldHistStageCd432 J κmin σ:=by
  unfold actualOldHistStageCd432 actualOldHistUniformMetricLower432
  have hG:=actualOldHistUniformGhatUpperPositive432 J κmin hmin
  have hH:=actualOldHistUniformHScalarUpperPositive432 J κmin hmin
  have hInv:=actualOldHistUniformModifiedInvUpperPositive432 J κmin σ hmin hσ
  apply div_pos _ (by norm_num)
  exact lt_min (by positivity) (inv_pos.mpr hInv)

/-- Both strict margins used in original rough and canonical rows:
the actual unmodified H and the actual modified H. -/
theorem actualOldHistStageCdMargins432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    actualOldHistStageCd432 J κmin σ<actualOldHistUniformMetricLower432 J κmin ∧
    2*actualOldHistStageCd432 J κmin σ≤
      (actualOldHistUniformModifiedInvUpper432 J κmin σ)⁻¹:=by
  have hc:=actualOldHistStageCdPositive432 J κmin σ hmin hσ
  have h1:=min_le_left (actualOldHistUniformMetricLower432 J κmin)
    (actualOldHistUniformModifiedInvUpper432 J κmin σ)⁻¹
  have h2:=min_le_right (actualOldHistUniformMetricLower432 J κmin)
    (actualOldHistUniformModifiedInvUpper432 J κmin σ)⁻¹
  unfold actualOldHistStageCd432 at hc ⊢
  constructor <;> linarith

/-- Store level choices once, so input/output of consecutive
steps definitionally use one row base. The C3 complement choices
are separate actual numerical spectral/dominance obligations. -/
def actualOldHistAdjacentRowConstants432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds):ActualOrdinaryRowConstants where
  σfine:=σ
  σout:=σ'
  cdfine:=actualOldHistStageCd432 J κmin σ
  cdout:=actualOldHistStageCd432 K κmin σ'
  γ3:=γ3
  fineRoot:=actualOldHistStageRootBounds432 J κmin σ
  outRoot:=actualOldHistStageRootBounds432 K κmin σ'
  complementRoot:=complement

theorem actualOldHistAdjacentRowFineChoice432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds)(hmin:0<κmin)(hσ:0≤σ):
    ActualOldHistUniformRowChoice432 J κmin
      (actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 complement):=by
  have hc:=actualOldHistStageCdPositive432 J κmin σ hmin hσ
  have hMargin:=actualOldHistStageCdMargins432 J κmin σ hmin hσ
  have hLo:=actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hNonneg:0≤(actualOldHistUniformModifiedInvLower432 J κmin)⁻¹:=(inv_pos.mpr hLo).le
  refine ⟨hσ,hc,hc,?_,?_,?_⟩ <;>
    simp only [actualOldHistAdjacentRowConstants432,actualOldHistStageRootBounds432]
  · linarith
  · linarith [hMargin.2]
  · linarith

theorem actualOldHistAdjacentRowShared432 (J K T:ℕ)(κmin σ σ' σ'' γ γ':ℝ)
    (complement complement':ActualRootBounds):
    let r:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ complement
    let r':=actualOldHistAdjacentRowConstants432 K T κmin σ' σ'' γ' complement'
    r.σout=r'.σfine ∧ r.cdout=r'.cdfine ∧ r.outRoot=r'.fineRoot:=by
  exact ⟨rfl,rfl,rfl⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistAdjacentRowFineChoice432
#print axioms Step17Source.Occupied.HardTwo.actualOldHistAdjacentRowShared432
