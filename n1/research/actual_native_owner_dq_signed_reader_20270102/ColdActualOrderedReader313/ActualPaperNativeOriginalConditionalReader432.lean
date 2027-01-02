import ActualPaperNativeOriginalCarrierLinearMap432
import ActualPaperNativeOriginalMarkedRelay432
/-! Actual original conditional reader: a whole fine marked
linear functional is transported by the literal integrated forest
carrier on an arbitrary coarse ket. Evaluation commutes with the
CLM integral under explicit actual map integrability, so hRead is
derived rather than selected independently. -/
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

def actualPaperNativeOriginalConditionalReader432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)
    (T:StepData (More N₀) (More N₁))(q:YM.Push.SectorMeasure.Chi)(d:ℝ)(Q:Op SU.Slot)
    (f:Orbit N₀→Phys N₀→L[ℂ]ℂ)(W:Orbit N₁):Phys N₁→L[ℂ]ℂ:=
  ∫ V:Orbit N₀,(f V).comp
    (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W) ∂city N₀

theorem actualPaperNativeOriginalConditionalReaderApply432
    (f:Orbit N₀→Phys N₀→L[ℂ]ℂ)(W:Orbit N₁)
    (hI:Integrable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀)):
    actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f W
      (denZ R' P A' W)=
      ∫ V:Orbit N₀,f V (integrated P A R' A' G T q d Q V W) ∂city N₀:=by
  unfold actualPaperNativeOriginalConditionalReader432
  rw [ContinuousLinearMap.integral_apply hI]
  apply integral_congr_ae
  filter_upwards [] with V
  rw [ContinuousLinearMap.comp_apply,actualPaperNativeOriginalIntegratedCLMApply432]

theorem actualPaperNativeOriginalConditionalReaderNormalized432
    (E:RelayZ R P A R' A' G T q d Q)
    (f:Orbit N₀→Phys N₀→L[ℂ]ℂ)
    (hm:Integrable (fun X:Orbit N₀×Orbit N₁=>f X.1 (integrated P A R' A' G T q d Q X.1 X.2))
      ((city N₀).prod (city N₁)))
    (hI:∀ᵐW:Orbit N₁ ∂city N₁,Integrable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀)):
    actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f)/partitionZ R' P A':=by
  apply actualPaperNativeOriginalMarkedRelayNormalized432 E f _ hm
  filter_upwards [hI] with W hW
  exact (actualPaperNativeOriginalConditionalReaderApply432 f W hW).symm
end
end Paper
#print axioms Paper.actualPaperNativeOriginalConditionalReaderApply432
#print axioms Paper.actualPaperNativeOriginalConditionalReaderNormalized432
