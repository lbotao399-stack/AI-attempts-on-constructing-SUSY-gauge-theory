import ActualPaperNativeOriginalGaugeMarkedRelay432

/-! Bounded measurable original scalar gauge-tag markers satisfy the marked product integrability from the original RelayZ.fed. -/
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


theorem actualPaperNativeOriginalBoundedGaugeMarkRelay432
    (E:RelayZ R P A R' A' G T q d Q)(h:Orbit N₀→ℂ)(C₀:ℝ)
    (hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    actualPaperNativeOriginalLinearMarked432 R P A (actualPaperNativeOriginalGaugeMark432 N₀ h)/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h))/partitionZ R' P A':=by
  apply actualPaperNativeOriginalGaugeMarkRelayNormalized432 E h
  have hf:Integrable (fun X:Orbit N₀×Orbit N₁=>inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q X.1 X.2))
      ((city N₀).prod (city N₁)):=(innerSL ℂ (mateK N₀)).integrable_comp E.fed
  have hm:Integrable (fun X:Orbit N₀×Orbit N₁=>h X.1*inner ℂ (mateK N₀)
      (integrated P A R' A' G T q d Q X.1 X.2)) ((city N₀).prod (city N₁)):=
    hf.bdd_mul (hMeas.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X=>hBound X.1)
  simpa only [actualPaperNativeOriginalGaugeMarkApply432] using hm

end
end Paper
#print axioms Paper.actualPaperNativeOriginalBoundedGaugeMarkRelay432
