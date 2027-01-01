import ActualOldNativeNProductSymmetry432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
def actualOldNativeNOutgoingJCap432(K:ℕ)(κmin σ' γ:ℝ)(B:ActualRootBounds):ℝ:=
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  max (Real.sqrt next.cdfine) (actualOldHistUniformEllCap432 K κmin next)
theorem actualOldNativeNOutgoingUniform432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B)):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    let JJ:=actualOldNativeNOutgoingJCap432 step.J κmin σ' γ B
    let HI:=actualOldHistUniformModifiedInvEntryConst432 step.J κmin σ'
    (∀i j,DifferentiableAt ℂ (fun q=>actualJSymbol O row.σout row.cdout row.outRoot q i j) p)∧
    (∀i j,‖actualJSymbol O row.σout row.cdout row.outRoot p i j‖≤JJ)∧
    (∀i j,DifferentiableAt ℂ (fun q=>actualModifiedHinv O row.σout q i j) p)∧
    (∀i j,‖actualModifiedHinv O row.σout p i j‖≤HI)∧
    (∀i j,‖histDnext 2 p i j‖≤actualOldHistUniformDEntry432):=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  let w:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  let JJ:=actualOldNativeNOutgoingJCap432 K κmin σ' γ B
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ B hmin hσ'
  have hwH:w≤actualOldHistUniformHWidth432 K κmin:=min_le_left _ _
  have hw0:w≤1/100:=(min_le_right _ _).trans (min_le_left _ _)
  have hwO:w≤actualOldHistUniformContourWidth432 K κmin next:=(min_le_right _ _).trans (min_le_right _ _)
  have hpH:=actualOldNativeThinBoxMono432 w _ hwH p hp
  have hpO:=actualOldNativeThinBoxMono432 w _ hwO p hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    change DifferentiableAt ℂ (fun q=>actualJSymbol O next.σfine next.cdfine next.fineRoot q i j) p
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryDifferentiableAt432
    intro u v
    exact (actualOldDiagonalHistoryUniformEllDifferentiable432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext u v
      _ hpO).differentiableAt ((actualHistoryComplexBoxIsOpen432 _).mem_nhds hpO)
  · intro i j
    change ‖actualJSymbol O next.σfine next.cdfine next.fineRoot p i j‖≤JJ
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryBound432 _ _ _ _ _ JJ
      ((Real.sqrt_nonneg _).trans (le_max_left _ _)) (le_max_left _ _)
    intro u v
    exact (actualOldDiagonalHistoryUniformEllEntryBound432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext _
      hpO u v).trans (le_max_right _ _)
  · intro i j
    change DifferentiableAt ℂ (fun q=>actualModifiedHinv O σ' q i j) p
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    have hH:AnalyticAt ℂ (actualRegularHsymbol (actualOldDiagonalHistory432 (steps++[step]))) p:=
      (actualOldDiagonalHistoryUniformMetricAnalytic432 K (steps++[step]) hAO hK1 κmin hmin hκO).2.2.1 p hpH
    have hd:=actualOldDiagonalHistoryUniformRegularDetNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO p hpH
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (actualModifiedHistoryHinvAnalyticAt432 _ σ' p hH hd)) i) j).differentiableAt
  · intro i j
    change ‖actualModifiedHinv O σ' p i j‖≤_
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 K (steps++[step]) hAO hK1 κmin hmin hκO σ' hσ' p hpH i j
  · intro i j
    exact actualOldHistUniformDnextEntryUpper432 2 p
      (actualHistPhysicalBoxNumerical432 w hw0 p hp) i j
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNOutgoingUniform432
