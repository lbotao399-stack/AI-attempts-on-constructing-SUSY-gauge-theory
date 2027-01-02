import ActualOldNativeScheduledFiveContourRates432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- The actual scheduled scalar functions depend on the incoming and
outgoing history indices and fixed κmin,D, not L. To establish positivity
before L, use one auxiliary admissible positive odd step at a sufficiently
large block. Only the scalar fields of that receipt are retained; no
physical field or chosen actual step is replaced. -/
theorem actualOldNativeScheduledBeforeLScalarPrices432
    (J K:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hK:4≤K)
    (hJK:K≤J)(hKJ:J≤K+1)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
    0<row.cdfine ∧ 0<actualOldNativeScheduledFiveRate432 J K κmin D ∧
      0≤actualOldNativeScheduledMfCap432 J K κmin D ∧
      0≤actualOldNativeScheduledMnCap432 J K κmin D ∧
      0≤actualOldHistUniformEllCap432 J κmin row ∧
      0≤actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D):=by
  intro row
  obtain ⟨n,hn⟩:=exists_nat_ge (actualOldNativeC3BlockSquareThreshold432 J κmin D)
  let s:ActualOrdinaryHistoryStep:=⟨2*n+3,by omega,K,κmin⟩
  have hOdd:s.L%2=1:=by dsimp [s];omega
  have hL:3≤s.L:=by dsimp [s];omega
  have hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(s.L:ℝ)^2:=by
    apply hn.trans
    change (n:ℝ)≤((2*n+3:ℕ):ℝ)^2
    push_cast
    nlinarith [show 0≤(n:ℝ) by positivity]
  have hs:=actualOldNativeScheduledFiveContourRates432 J steps s hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ (le_rfl:κmin≤κmin) D hD hDen hBlock
  have hc:0<row.cdfine:=by
    change 0<actualOldHistStageCd432 J κmin (actualOldNativeC3StageSigma432 J κmin D)
    exact actualOldHistStageCdPositive432 J κmin _ hmin
      (actualOldNativeC3StageSigmaPositive432 J κmin D).le
  exact ⟨hc,hs.ηpos,hs.fineNonneg,hs.noiseNonneg,hs.ellFineNonneg,hs.ellCoarseNonneg⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledBeforeLScalarPrices432
