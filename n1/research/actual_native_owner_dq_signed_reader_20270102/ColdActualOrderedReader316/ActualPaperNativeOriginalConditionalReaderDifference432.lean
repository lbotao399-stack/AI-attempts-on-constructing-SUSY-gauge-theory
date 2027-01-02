import ActualPaperNativeOriginalConditionalReader432
/-! Same actual carrier transports the difference of TWO actual fine
readers, not the difference of independently fitted operators.
Conditional linearity is exact under integrability of both CLM maps;
no estimate of the physical measured/retained initial difference. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
variable {m C B:Side}{j:ℕ}
variable {A:Loom (Scree.mid m B)}{R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B
theorem actualPaperNativeOriginalConditionalReaderSub432
    (f g:Orbit N₀→Phys N₀→L[ℂ]ℂ)(W:Orbit N₁)
    (hf:Integrable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀))
    (hg:Integrable (fun V:Orbit N₀=>(g V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀)):
    actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q (f-g) W=
      actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f W-
      actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q g W:=by
  unfold actualPaperNativeOriginalConditionalReader432
  simp only [Pi.sub_apply,ContinuousLinearMap.sub_comp]
  exact integral_sub hf hg
end
end Paper
#print axioms Paper.actualPaperNativeOriginalConditionalReaderSub432
