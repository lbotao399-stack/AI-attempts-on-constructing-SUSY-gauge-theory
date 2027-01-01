import ActualOldUniformRowChoiceProducer432
import ActualOldUniformEllWeightedCover432
import ActualHistoryUniformAdmissionAppend432

/-! Same actual old Wilson-start chronological neighboring stage
choice, literal output = next input. Actual J Gram, dual, and
cover bound on both adjacent histories; no complement fit or
artificial row choice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix ComplexOrder MatrixOrder

theorem actualOldHistorySnoc432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep):
    actualOldDiagonalHistory432 (steps++[step])=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step:=by
  simp [actualOldDiagonalHistory432,List.foldl_append]

theorem actualOldAdjacentOutgoingJGramDual432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (hJ4:4≤step.J)(hJ:step.J≤J)(hJ':J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hκ':κmin≤step.κ)(hσ':0≤σ')
    (complement:ActualRootBounds)(p:HistMomentum)
    (hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
    let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
    (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ*
      actualJSymbol O row.σout row.cdout row.outRoot p=actualModifiedH O row.σout p∧
    actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
      (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ∧
    (actualModifiedHinv O row.σout p).IsHermitian∧IsUnit (actualModifiedHinv O row.σout p):=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
  let next:=actualOldHistAdjacentRowConstants432 step.J step.J κmin σ' σ' γ3 complement
  have hNew:ActualHistUniformAdmission432 step.J (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hJ4 hJ hJ'
  have hκNew:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s
      exact hκ'
  have hChoice:ActualOldHistUniformRowChoice432 step.J κmin next:=
    actualOldHistAdjacentRowFineChoice432 step.J step.J κmin σ' σ' γ3 complement hmin hσ'
  have hG:=actualOldUniformJGram432 step.J (steps++[step]) hNew (by omega) κmin hmin hκNew next hChoice p hp
  have hD:=actualOldUniformJDual432 step.J (steps++[step]) hNew (by omega) κmin hmin hκNew next hChoice p hp
  have hReal:=actualHistoryRealCompactInsideCube432 _ hp
  have hK:=actualOldModifiedHistoryHinvPosDefReal432 (steps++[step])
    (fun s hs=>by have h:=(actualHistAdmissionWidths432 _ _ hNew s hs).2.1; omega)
    (fun s hs=>hmin.trans_le (hκNew s hs)) σ' hσ' p hReal
  rw [actualOldHistorySnoc432] at hG hD hK
  exact ⟨hG,hD,hK.1,hK.isUnit⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAdjacentOutgoingJGramDual432
