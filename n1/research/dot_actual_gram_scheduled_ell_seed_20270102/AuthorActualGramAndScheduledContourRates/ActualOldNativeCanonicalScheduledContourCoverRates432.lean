import ActualOldNativeScheduledFiveContourRates432
/-! Exact original scheduled actual Fourier coefficient rates in the
lift-length form consumed by the literal marked AG row/fold source.
No new analytic estimate: same original stage admission, S and row. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Set MeasureTheory
noncomputable section

theorem actualOldNativeCanonicalScheduledContourCoverRates432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let η:=actualOldNativeScheduledFiveRate432 J step.J κmin D
    let Kf:=actualOldNativeScheduledMfCap432 J step.J κmin D
    let Kn:=actualOldNativeScheduledMnCap432 J step.J κmin D
    let Kcomp:=actualOldNativeScheduledNCap432 J step.J κmin D
    let Kfine:=actualOldHistUniformEllCap432 J κmin row
    let Kcoarse:=actualOldHistUniformEllCap432 step.J κmin
      (actualOldNativeScheduledOutEllRow432 J step.J κmin D)
    0<η∧0≤Kf∧0≤Kn∧0≤Kcomp∧0≤Kfine∧0≤Kcoarse∧
    (∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀z a b,|actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOrdinaryMn S step row)) z a b|≤
      Kn*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀z a b,|actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOrdinaryN S step row)) z a b|≤
      Kcomp*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀z a b,|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)) z a b|≤
      Kfine*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀z a b,|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
        row.σout row.cdout row.outRoot)) z a b|≤
      Kcoarse*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  intro S row η Kf Kn Kcomp Kfine Kcoarse
  have h:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  refine ⟨h.ηpos,h.fineNonneg,h.noiseNonneg,h.compNonneg,h.ellFineNonneg,h.ellCoarseNonneg,?_,?_,?_,?_,?_⟩
  · intro r z a b
    simpa only [S,row,η,Kf,Kn,Kcomp,Kfine,Kcoarse,actualOrdinaryEllCoverLength432,canonicalRoute_length] using h.mf r z a b
  · intro z a b
    simpa only [S,row,η,Kf,Kn,Kcomp,Kfine,Kcoarse,actualOrdinaryEllCoverLength432,canonicalRoute_length] using h.mn z a b
  · intro z a b
    simpa only [S,row,η,Kf,Kn,Kcomp,Kfine,Kcoarse,actualOrdinaryEllCoverLength432,canonicalRoute_length] using h.comp z a b
  · intro z a b
    simpa only [S,row,η,Kf,Kn,Kcomp,Kfine,Kcoarse,actualOrdinaryEllCoverLength432,canonicalRoute_length] using h.ellFine z a b
  · intro z a b
    simpa only [S,row,η,Kf,Kn,Kcomp,Kfine,Kcoarse,actualOrdinaryEllCoverLength432,canonicalRoute_length] using h.ellCoarse z a b
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalScheduledContourCoverRates432
