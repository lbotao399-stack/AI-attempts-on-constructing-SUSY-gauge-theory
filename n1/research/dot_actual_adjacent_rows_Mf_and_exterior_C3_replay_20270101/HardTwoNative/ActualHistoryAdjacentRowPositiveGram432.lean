import ActualHistoryUniformRowChoiceProducer432
import ActualHistoryPositiveRowGram432
import ActualHistoryAdjacentRowEllCover432

/-! Literal generated shared fine numerical row supplies the
positive root interval and J Gram, rather than a fit to an
independently supplied M,N matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix

theorem actualHistAdjacentRowJGram432
    (J K:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin σ σ' γ3:ℝ)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hσ:0≤σ)
    (complement:ActualRootBounds)(p:HistMomentum)
    (hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    let row:=actualHistAdjacentRowConstants432 J K κmin σ σ' γ3 complement
    (actualJSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p)ᴴ *
      actualJSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p =
      actualModifiedH (actualDiagonalHistory steps) row.σfine p:=by
  exact actualDiagonalHistoryUniformJGram432 J steps hA hJ κmin hmin hκ _
    (actualHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 complement hmin hσ) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAdjacentRowJGram432
