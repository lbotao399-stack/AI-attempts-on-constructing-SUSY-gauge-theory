import ActualPaperNativeOriginalConditionalReader432
import ActualPaperNativeOriginalIntegralEnvelope432
import Mathlib.Analysis.Normed.Operator.Bilinear
/-! Actual integrated forest operator envelope and literal
fine reader envelope jointly imply actual reader measurability,
boundedness and evaluated integrability on the same original orbit.
No independent fitted hRead. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {R:GramM (Scree.mid m B)}{P:Grasp Y B e}{A:Loom (Scree.mid m B)}
variable {R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B
local notation "Ω"=>Orbit N₀×Orbit N₁
local instance (N:Side):MeasurableSpace (Phys N→L[ℂ]ℂ):=borel _
local instance (N:Side):BorelSpace (Phys N→L[ℂ]ℂ):=⟨rfl⟩
local instance (N M:Side):MeasurableSpace (Phys N→L[ℂ]Phys M):=borel _
local instance (N M:Side):BorelSpace (Phys N→L[ℂ]Phys M):=⟨rfl⟩
theorem actualPaperNativeOriginalReaderJointEnvelope432(f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hf:RG.Envelope f)
    (hL:RG.Envelope (fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2)):
    RG.Envelope (fun z:Ω=>(f z.1).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2)):=by
  let L:=fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2
  obtain ⟨C,hC⟩:=hf.cost
  obtain ⟨D,hD⟩:=hL.cost
  have hc:Continuous (fun p:(Phys N₀→L[ℂ]ℂ)×(Phys N₁→L[ℂ]Phys N₀)=>p.1.comp p.2):=by
    exact ((ContinuousLinearMap.compL ℂ (Phys N₁) (Phys N₀) ℂ).continuous.comp continuous_fst).clm_apply continuous_snd
  refine ⟨hc.measurable.comp ((hf.meas.comp measurable_fst).prodMk hL.meas),C*D,?_⟩
  intro z
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC z.1) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z.1)))

theorem actualPaperNativeOriginalReaderEnvelope432(f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hf:RG.Envelope f)
    (hL:RG.Envelope (fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2)):
    RG.Envelope (actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f):=by
  exact actualPaperNativeEnvelopeIntegral432 (city N₀) _
    (actualPaperNativeOriginalReaderJointEnvelope432 f hf hL)

theorem actualPaperNativeOriginalReaderSectionIntegrable432(f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hf:RG.Envelope f)
    (hL:RG.Envelope (fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2))
    (W:Orbit N₁):
    Integrable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀):=
  actualPaperNativeEnvelopeIntegrable432 _ (actualPaperNativeEnvelopeSection432 _ (actualPaperNativeOriginalReaderJointEnvelope432 f hf hL) W) _

theorem actualPaperNativeOriginalReaderEvaluatedIntegrable432(f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hf:RG.Envelope f)
    (hL:RG.Envelope (fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2))
    (hD:RG.Envelope (denZ R' P A')):
    Integrable (fun z:Ω=>f z.1 (integrated P A R' A' G T q d Q z.1 z.2)) ((city N₀).prod (city N₁)):=by
  let F:=fun z:Ω=>(f z.1).comp (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2)
  have hF:=actualPaperNativeOriginalReaderJointEnvelope432 f hf hL
  obtain ⟨C,hC⟩:=hF.cost
  obtain ⟨D,hD'⟩:=hD.cost
  have hp:RG.Envelope (fun z:Ω=>F z (denZ R' P A' z.2)):=by
    have hc:Continuous (fun p:(Phys N₁→L[ℂ]ℂ)×Phys N₁=>p.1 p.2):=continuous_fst.clm_apply continuous_snd
    refine ⟨hc.measurable.comp (hF.meas.prodMk (hD.meas.comp measurable_snd)),C*D,?_⟩
    intro z
    exact ((F z).le_opNorm _).trans (mul_le_mul (hC z) (hD' z.2) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))
  have he:(fun z:Ω=>F z (denZ R' P A' z.2))=(fun z:Ω=>f z.1 (integrated P A R' A' G T q d Q z.1 z.2)):=by
    funext z
    simp only [F,ContinuousLinearMap.comp_apply,actualPaperNativeOriginalIntegratedCLMApply432]
  rw [←he]
  exact actualPaperNativeEnvelopeIntegrable432 _ hp _

theorem actualPaperNativeOriginalReaderEnvelopeNormalized432
    (E:RelayZ R P A R' A' G T q d Q)(f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hf:RG.Envelope f)
    (hL:RG.Envelope (fun z:Ω=>actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q z.1 z.2))
    (hD:RG.Envelope (denZ R' P A')):
    actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f)/partitionZ R' P A':=by
  apply actualPaperNativeOriginalConditionalReaderNormalized432 E f
  · exact actualPaperNativeOriginalReaderEvaluatedIntegrable432 f hf hL hD
  · exact Filter.Eventually.of_forall (actualPaperNativeOriginalReaderSectionIntegrable432 f hf hL)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalReaderJointEnvelope432
#print axioms Paper.actualPaperNativeOriginalReaderEnvelope432
#print axioms Paper.actualPaperNativeOriginalReaderSectionIntegrable432

#print axioms Paper.actualPaperNativeOriginalReaderEvaluatedIntegrable432
#print axioms Paper.actualPaperNativeOriginalReaderEnvelopeNormalized432
