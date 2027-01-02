import ActualOldNativeScheduledLiteralHistoryPrefix432
import ActualOldNativeScheduledFiveContourRates432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

/-- Actual original contour supplier at every literal admitted history
cut. The actual five physical Fourier rate receipts use the same
`actualOldDiagonalHistory432 pre` and exact next original row, not
the auxiliary empty history used solely for fixed scalar positivity.
The common block threshold is paid by the all-history pre-admission.
Both actual curvature coefficients are positive. -/
noncomputable abbrev actualOldNativeLiteralHistoryContourReceipts432 :=
  fun (Jstart:ℕ)(pre post:List ActualOrdinaryHistoryStep)(s:ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 Jstart (pre++s::post))
    (κmin D:ℝ)(hmin:0<κmin)(hD:0≤D)
    (hκ:∀t∈pre++s::post,κmin≤t.κ)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 (actualHistCurrentJ432 Jstart pre) κmin D≤(s.L:ℝ)^2) =>
  let J:=actualHistCurrentJ432 Jstart pre
  let K:=s.J
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let hP:=actualOldNativeScheduledLiteralHistoryPrefix432 Jstart Jstart le_rfl pre post s hA
  have hJ:1≤J:=by have h1:=hP.2.2.2.2.1;have h2:=hP.2.2.2.2.2.1;omega
  have hκpre:∀t∈pre,κmin≤t.κ:=by
    intro t ht
    exact hκ t (List.mem_append_left _ ht)
  have hκs:κmin≤s.κ:=hκ s (List.mem_append_right _ (List.mem_cons_self))
  have hcdF:0<row.cdfine:=by
    change 0<actualOldHistStageCd432 J κmin (actualOldNativeC3StageSigma432 J κmin D)
    exact actualOldHistStageCdPositive432 J κmin _ hmin (actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hcdC:0<row.cdout:=by
    change 0<actualOldHistStageCd432 K κmin (actualOldNativeC3StageSigma432 K κmin D)
    exact actualOldHistStageCdPositive432 K κmin _ hmin (actualOldNativeC3StageSigmaPositive432 K κmin D).le
  And.intro hcdF (And.intro hcdC (actualOldNativeScheduledFiveContourRates432 J pre s hP.1 hJ
    hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1
    κmin hmin hκpre hκs D hD hDen hBlock))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralHistoryContourReceipts432
