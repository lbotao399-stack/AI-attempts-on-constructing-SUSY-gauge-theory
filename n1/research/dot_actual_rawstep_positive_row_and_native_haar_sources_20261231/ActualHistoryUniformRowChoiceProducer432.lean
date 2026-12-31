import ActualHistoryUniformContourStageInterval432

/-! Literal shared stage choice for the two neighboring ordinary
positive-row transforms. A stage is stored once and reused as
output of the preceding transform and input of the next. Choice
is numerical before L; no measured covariance or projector refit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistStageCd432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  min (actualHistUniformMetricLower432 J κmin)
      (actualHistUniformModifiedInvUpper432 J κmin σ)⁻¹/4

def actualHistStageRootBounds432 (J:ℕ)(κmin σ:ℝ):ActualRootBounds where
  lower:=actualHistStageCd432 J κmin σ
  upper:=1+(actualHistUniformModifiedInvLower432 J κmin)⁻¹+
    actualHistStageCd432 J κmin σ

theorem actualHistStageCdPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):0<actualHistStageCd432 J κmin σ:=by
  unfold actualHistStageCd432 actualHistUniformMetricLower432
  have hG:=actualHistUniformGhatUpperPositive432 J κmin hmin
  have hH:=actualHistUniformHScalarUpperPositive432 J κmin hmin
  have hInv:=actualHistUniformModifiedInvUpperPositive432 J κmin σ hmin hσ
  apply div_pos _ (by norm_num)
  exact lt_min (by positivity) (inv_pos.mpr hInv)

/-- Both strict margins used in original rough and canonical rows:
the actual unmodified H and the actual modified H. -/
theorem actualHistStageCdMargins432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    actualHistStageCd432 J κmin σ<actualHistUniformMetricLower432 J κmin ∧
    2*actualHistStageCd432 J κmin σ≤
      (actualHistUniformModifiedInvUpper432 J κmin σ)⁻¹:=by
  have hc:=actualHistStageCdPositive432 J κmin σ hmin hσ
  have h1:=min_le_left (actualHistUniformMetricLower432 J κmin)
    (actualHistUniformModifiedInvUpper432 J κmin σ)⁻¹
  have h2:=min_le_right (actualHistUniformMetricLower432 J κmin)
    (actualHistUniformModifiedInvUpper432 J κmin σ)⁻¹
  unfold actualHistStageCd432 at hc ⊢
  constructor <;> linarith

/-- Store level choices once, so input/output of consecutive
steps definitionally use one row base. The C3 complement choices
are separate actual numerical spectral/dominance obligations. -/
def actualHistAdjacentRowConstants432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds):ActualOrdinaryRowConstants where
  σfine:=σ
  σout:=σ'
  cdfine:=actualHistStageCd432 J κmin σ
  cdout:=actualHistStageCd432 K κmin σ'
  γ3:=γ3
  fineRoot:=actualHistStageRootBounds432 J κmin σ
  outRoot:=actualHistStageRootBounds432 K κmin σ'
  complementRoot:=complement

theorem actualHistAdjacentRowFineChoice432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds)(hmin:0<κmin)(hσ:0≤σ):
    ActualHistUniformRowChoice432 J κmin
      (actualHistAdjacentRowConstants432 J K κmin σ σ' γ3 complement):=by
  have hc:=actualHistStageCdPositive432 J κmin σ hmin hσ
  have hMargin:=actualHistStageCdMargins432 J κmin σ hmin hσ
  have hLo:=actualHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hNonneg:0≤(actualHistUniformModifiedInvLower432 J κmin)⁻¹:=(inv_pos.mpr hLo).le
  refine ⟨hσ,hc,hc,?_,?_,?_⟩ <;>
    simp only [actualHistAdjacentRowConstants432,actualHistStageRootBounds432]
  · linarith
  · linarith [hMargin.2]
  · linarith

theorem actualHistAdjacentRowShared432 (J K T:ℕ)(κmin σ σ' σ'' γ γ':ℝ)
    (complement complement':ActualRootBounds):
    let r:=actualHistAdjacentRowConstants432 J K κmin σ σ' γ complement
    let r':=actualHistAdjacentRowConstants432 K T κmin σ' σ'' γ' complement'
    r.σout=r'.σfine ∧ r.cdout=r'.cdfine ∧ r.outRoot=r'.fineRoot:=by
  exact ⟨rfl,rfl,rfl⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAdjacentRowFineChoice432
#print axioms Step17Source.Occupied.HardTwo.actualHistAdjacentRowShared432
