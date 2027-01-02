import ActualBufferedHeatEyesPrefix432
/-! Exact original terminal heat numerator reentry from same original
city denZ and literal Heat.Eyes on FleetS. Original Roof gives actual
diagonal raw mark wherever original hard primal is nonzero. No
arbitrary HRead, no simple Wilson or fitted heat assumption. -/
namespace Paper
open YM YM.CF YM.CF.Window YM.CF.Tulip YM.CF.Lat YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Paige YM.CF.Vault YM.CF.Tulip YM.CF.Brace YM.CF.Phase YM.CF.Fock YM.CF.Scroll YM.CF.Spark YM.CF.RP YM.CF.Buffered YM.CF.Buffered.Heat YM.CF.Buffered.Advance YM.CF.Dial YM.Lattice YM.RG YM.Wilson MeasureTheory Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace Classical BigOperators
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
variable {m B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (Thread j)}{e:ℝ}
local notation "N" => CSide m B
variable (P:Grasp Y B e)(X:GramM (CSide m B))(R:Loom (CSide m B))(p:Pinning m B)
  (W:Scroll m B (Brace.northZ m B))(clip:Clip)(u:ℝ)
theorem actualBufferedHeatTerminalRead432
    (eyes:Heat.Eyes P X R p W clip u)
    {d:ℝ}{k:ℕ}(hR:Roof N d e k R)(hD:X.p.threshold≤d)
    (hFleet:Rue.IsleB SU.group X.p.threshold)
    (f:Mark N)
    (hI:Integrable (heatTerm p W clip X.beta X.p.threshold e u (Brace.northZ m B)
      (Heat.insertTop (Heat.both f))) (wheel m B)):
    actualPaperNativeOriginalLinearMarked432 X P R (fun V=>actualBufferedNativeLetterRead432 N (f (drawn R V)))=
      heatNum p W clip X.beta X.p.threshold e u (Brace.northZ m B) (Heat.insertTop (Heat.both f)):=by
  let T:=heatTerm p W clip X.beta X.p.threshold e u (Brace.northZ m B) (Heat.insertTop (Heat.both f))
  let Y₀:=fun V:Pane N=>∫x:Cue m,T (V,x) ∂rains m
  have hT (V:Orbit N)(hV:Rue.FleetS X.p.threshold V.1):
      actualBufferedNativeLetterRead432 N (f (drawn R V)) (denZ X P R V)=Y₀ V.1:=by
    unfold actualBufferedNativeLetterRead432
    rw [ContinuousLinearMap.comp_apply]
    change inner ℂ (mateK N) (acts (f (drawn R V)) (denZ X P R V))=_
    rw [eyes V hV (f (drawn R V))]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hc:V.1∈Nova.Calm SU.group (Domain m B) X.p.threshold
    · have hraw:R V=V.1:=YM.CF.Vale.Grace.Robes.solar V R hR X.p hD hc
      unfold T Heat.insertTop Heat.both drawn
      rw [hraw]
      unfold heatTerm
      by_cases hz:(V.1,z)∈TallyR m B e 0
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
    · have hz:Nova.primal clip (Domain m B) X.beta X.p.threshold V.1=0:=Set.indicator_of_notMem hc _
      unfold T heatTerm
      simp [hz]
  have hAe:∀ᵐ V:Orbit N∂city N,Rue.FleetS X.p.threshold V.1:=
    (Measure.quasiMeasurePreserving_fst (μ:=prior SU.group (More N)) (ν:=depot N)).ae (hFleet (More N))
  unfold actualPaperNativeOriginalLinearMarked432 heatNum
  change (∫ V:Orbit N,actualBufferedNativeLetterRead432 N (f (drawn R V)) (denZ X P R V) ∂city N)=
     ∫z:Pack m B,T z ∂wheel m B
  rw [integral_congr_ae (hAe.mono hT)]
  change (∫ V:Orbit N,Y₀ V.1 ∂(prior SU.group (More N)).prod (depot N))=∫z:Pack m B,T z ∂wheel m B
  have hY:Integrable Y₀ (prior SU.group (More N)):=hI.integral_prod_left
  rw [integral_prod _ (hY.comp_fst (depot N))]
  simp only [integral_const,probReal_univ,one_smul]
  exact (integral_prod T hI).symm
end
end Paper
#print axioms Paper.actualBufferedHeatTerminalRead432
