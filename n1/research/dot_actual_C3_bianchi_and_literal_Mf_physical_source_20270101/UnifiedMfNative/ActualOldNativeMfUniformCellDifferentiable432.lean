import ActualOldNativeTUniformAnalytic432
import ActualOldNativeMfUniformOldHistory432
import ActualOldNativeMfCellDifferentiableAt432

/-! Actual complete M_f cell differentiable throughout the
same before-L uniform box, from literal old J contour integrals,
actual modified inverse, and actual corrected T. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeMfUniformCellDifferentiable432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)
    (a b:HistDoubledTwo):
    DifferentiableAt ℂ (fun q=>actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C) r q a b) p:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ3 C
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hTWidth:w≤actualOldNativeTUniformWidth432 J K κmin:=hwu.trans (min_le_left _ _)
  have hwH:w≤actualOldHistUniformHWidth432 J κmin:=(hTWidth.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwF:w≤actualOldHistUniformContourWidth432 J κmin row:=(hwu.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hwO:w≤actualOldHistUniformContourWidth432 K κmin next:=(hwu.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hk(l:HistAlias step.L):histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have hpNeg:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hrow:=actualOldHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 C hmin hσ
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ3 C hmin hσ'
  apply actualOldNativeMfCellDifferentiableAt432 S step row r p
  · intro l i j
    apply actualOldNativeJEntryDifferentiableAt432
    intro u v
    have hmem:=actualOldNativeThinBoxMono432 w _ hwF _ (hk l)
    exact (actualOldDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hrow u v
      _ hmem).differentiableAt ((actualHistoryComplexBoxIsOpen432 _).mem_nhds hmem)
  · intro l i j
    let k:=histAliasMomentum step.L p l
    have hmem:=actualOldNativeThinBoxMono432 w _ hwH k (hk l)
    have hH:AnalyticAt ℂ (actualRegularHsymbol S) k:=
      (actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ).2.2.1 k hmem
    have hd: (actualRegularHsymbol S k).det≠0:=
      actualOldDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ k hmem
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (actualModifiedHistoryHinvAnalyticAt432 S row.σfine k hH hd)) i)) j).differentiableAt
  · intro l i j
    have hT:=actualOldNativeTUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hTWidth p hp l
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hT) i)) j).differentiableAt
  · intro i j
    change DifferentiableAt ℂ (fun q=>actualJSymbol O next.σfine next.cdfine next.fineRoot q i j) (-p)
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryDifferentiableAt432
    intro u v
    have hmem:=actualOldNativeThinBoxMono432 w _ hwO (-p) hpNeg
    exact (actualOldDiagonalHistoryUniformEllDifferentiable432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext u v
      _ hmem).differentiableAt ((actualHistoryComplexBoxIsOpen432 _).mem_nhds hmem)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfUniformCellDifferentiable432
