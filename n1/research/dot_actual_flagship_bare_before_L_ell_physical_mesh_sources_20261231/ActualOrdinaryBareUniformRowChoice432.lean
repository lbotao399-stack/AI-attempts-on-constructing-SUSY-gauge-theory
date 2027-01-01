import ActualOrdinaryBareUniformContourStage432

/-! Literal shared stage choice for the two neighboring ordinary
positive-row transforms. A stage is stored once and reused as
output of the preceding transform and input of the next. Choice
is numerical before L; no measured covariance or projector refit. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualBareStageCd432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  min (actualBareUniformMetricLower432 J κmin)
      (actualBareUniformModifiedInvUpper432 J κmin σ)⁻¹/4

def actualBareStageRootBounds432 (J:ℕ)(κmin σ:ℝ):ActualRootBounds where
  lower:=actualBareStageCd432 J κmin σ
  upper:=1+(actualBareUniformModifiedInvLower432 J κmin)⁻¹+
    actualBareStageCd432 J κmin σ

theorem actualBareStageCdPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):0<actualBareStageCd432 J κmin σ:=by
  unfold actualBareStageCd432 actualBareUniformMetricLower432
  have hG:=actualBareUniformGhatUpperPositive432 J κmin hmin
  have hH:=actualBareUniformHScalarUpperPositive432 J κmin hmin
  have hInv:=actualBareUniformModifiedInvUpperPositive432 J κmin σ hmin hσ
  apply div_pos _ (by norm_num)
  exact lt_min (by positivity) (inv_pos.mpr hInv)

/-- Both strict margins used in original rough and canonical rows:
the actual unmodified H and the actual modified H. -/
theorem actualBareStageCdMargins432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    actualBareStageCd432 J κmin σ<actualBareUniformMetricLower432 J κmin ∧
    2*actualBareStageCd432 J κmin σ≤
      (actualBareUniformModifiedInvUpper432 J κmin σ)⁻¹:=by
  have hc:=actualBareStageCdPositive432 J κmin σ hmin hσ
  have h1:=min_le_left (actualBareUniformMetricLower432 J κmin)
    (actualBareUniformModifiedInvUpper432 J κmin σ)⁻¹
  have h2:=min_le_right (actualBareUniformMetricLower432 J κmin)
    (actualBareUniformModifiedInvUpper432 J κmin σ)⁻¹
  unfold actualBareStageCd432 at hc ⊢
  constructor <;> linarith

/-- Store level choices once, so input/output of consecutive
steps definitionally use one row base. The C3 complement choices
are separate actual numerical spectral/dominance obligations. -/
def actualBareAdjacentRowConstants432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds):ActualOrdinaryRowConstants where
  σfine:=σ
  σout:=σ'
  cdfine:=actualBareStageCd432 J κmin σ
  cdout:=actualBareStageCd432 K κmin σ'
  γ3:=γ3
  fineRoot:=actualBareStageRootBounds432 J κmin σ
  outRoot:=actualBareStageRootBounds432 K κmin σ'
  complementRoot:=complement

theorem actualBareAdjacentRowFineChoice432 (J K:ℕ)(κmin σ σ' γ3:ℝ)
    (complement:ActualRootBounds)(hmin:0<κmin)(hσ:0≤σ):
    ActualBareUniformRowChoice432 J κmin
      (actualBareAdjacentRowConstants432 J K κmin σ σ' γ3 complement):=by
  have hc:=actualBareStageCdPositive432 J κmin σ hmin hσ
  have hMargin:=actualBareStageCdMargins432 J κmin σ hmin hσ
  have hLo:=actualBareUniformModifiedInvLowerPositive432 J κmin hmin
  have hNonneg:0≤(actualBareUniformModifiedInvLower432 J κmin)⁻¹:=(inv_pos.mpr hLo).le
  refine ⟨hσ,hc,hc,?_,?_,?_⟩ <;>
    simp only [actualBareAdjacentRowConstants432,actualBareStageRootBounds432]
  · linarith
  · linarith [hMargin.2]
  · linarith

theorem actualBareAdjacentRowShared432 (J K T:ℕ)(κmin σ σ' σ'' γ γ':ℝ)
    (complement complement':ActualRootBounds):
    let r:=actualBareAdjacentRowConstants432 J K κmin σ σ' γ complement
    let r':=actualBareAdjacentRowConstants432 K T κmin σ' σ'' γ' complement'
    r.σout=r'.σfine ∧ r.cdout=r'.cdfine ∧ r.outRoot=r'.fineRoot:=by
  exact ⟨rfl,rfl,rfl⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareAdjacentRowFineChoice432
#print axioms Step17Source.Occupied.HardTwo.actualBareAdjacentRowShared432
