import ActualHistoryUniformRowChoiceProducer432
import ActualHistoryUniformEllTube432
import ActualPositiveContourReality432

/-! The actual shared stage row producer discharges the numerical
fine-row choice in the hard-two history uniform ell receiver.
The original coarsest J admission, positive stiffness, and
complement row choice remain literal input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

theorem actualHistAdjacentRowUniformEllCover432
    (J K:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin σ σ' γ3:ℝ)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hσ:0≤σ)
    (complement:ActualRootBounds):
    ActualOrdinaryEllCoverAbsSummable432 steps
      (actualHistAdjacentRowConstants432 J K κmin σ σ' γ3 complement):=by
  exact actualDiagonalHistoryUniformEllCoverAbs432 J steps hA hJ κmin hmin hκ
    _ (actualHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 complement hmin hσ)

theorem actualHistAdjacentRowUniformEllReality432
    (J K:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin σ σ' γ3:ℝ)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hσ:0≤σ)
    (complement:ActualRootBounds)(p:HistMomentum)
    (hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    let row:=actualHistAdjacentRowConstants432 J K κmin σ σ' γ3 complement
    actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot (-p)=
      (actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p).map star:=by
  exact actualDiagonalHistoryEllReality432 J steps hA hJ κmin hmin hκ _
    (actualHistAdjacentRowFineChoice432 J K κmin σ σ' γ3 complement hmin hσ) p hp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistAdjacentRowUniformEllCover432
#print axioms Step17Source.Occupied.Marked.actualHistAdjacentRowUniformEllReality432
