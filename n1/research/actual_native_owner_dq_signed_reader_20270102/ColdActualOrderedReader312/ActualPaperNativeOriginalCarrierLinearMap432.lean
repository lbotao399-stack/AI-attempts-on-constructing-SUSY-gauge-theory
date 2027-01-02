import ActualPaperNativeOriginalFireCLM432
import ActualPaperNativeOriginalScaleZCLM432
/-! Literal original forest carrier is a continuous linear map of
the coarse Fock ket, with actual density, reset scale, fire operator,
and cartsL. The output evaluated at the actual coarse denZ is exactly
the existing original carrier; no generic fitted map substituted. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.Tree YM.CF.Vault YM.Lattice YM.RG YM.Wilson MeasureTheory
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

def actualPaperNativeOriginalCarrierCLM432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)
    (T:StepData (More N₀) (More N₁))(q:YM.Push.SectorMeasure.Chi)(d:ℝ)(Q:Op SU.Slot)
    (F:Forest (ratio G))(V:Orbit N₀)(W:Orbit N₁):Phys N₁→L[ℂ] Phys N₀:=
  let X:=unionP (seine G F q d (A' W) (A V),A V)
  let h₁:Phys N₁→L[ℂ] Wave (Iota G):=hoist (switchG G).symm.toEmbedding ∅
  let h₂:=actualPaperNativeOriginalFireCLM432 (YM.CF.Vault.Thread j) G R'.J.M X
  let h₃:=actualPaperNativeOriginalScaleZCLM432 N₀ Q
  T.density R'.beta W.1 V.1 • (h₃.comp (h₂.comp h₁))

theorem actualPaperNativeOriginalCarrierCLMApply432(F:Forest (ratio G))(V:Orbit N₀)(W:Orbit N₁):
    actualPaperNativeOriginalCarrierCLM432 (j:=j) A R' A' G T q d Q F V W
      (denZ R' P A' W)=carrier P A R' A' G T q d Q F V W:=by
  unfold actualPaperNativeOriginalCarrierCLM432 carrier
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    actualPaperNativeOriginalScaleZCLMApply432,actualPaperNativeOriginalFireCLMApply432,cartsL]

def actualPaperNativeOriginalIntegratedCLM432
    (j:ℕ)(A:Loom N₀)(R':GramM N₁)(A':Loom N₁)(G:Ratio N₀ N₁)
    (T:StepData (More N₀) (More N₁))(q:YM.Push.SectorMeasure.Chi)(d:ℝ)(Q:Op SU.Slot)
    (V:Orbit N₀)(W:Orbit N₁):Phys N₁→L[ℂ] Phys N₀:=
  (Fintype.card (Forest (ratio G)):ℝ)⁻¹ •
    ∑ F:Forest (ratio G),actualPaperNativeOriginalCarrierCLM432 (j:=j) A R' A' G T q d Q F V W

theorem actualPaperNativeOriginalIntegratedCLMApply432(V:Orbit N₀)(W:Orbit N₁):
    actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W
      (denZ R' P A' W)=integrated P A R' A' G T q d Q V W:=by
  unfold actualPaperNativeOriginalIntegratedCLM432 integrated
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,actualPaperNativeOriginalCarrierCLMApply432]
end
end Paper
#print axioms Paper.actualPaperNativeOriginalCarrierCLMApply432
#print axioms Paper.actualPaperNativeOriginalIntegratedCLMApply432
