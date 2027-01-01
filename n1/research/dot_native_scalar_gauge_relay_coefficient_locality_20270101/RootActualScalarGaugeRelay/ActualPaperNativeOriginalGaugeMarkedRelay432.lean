import ActualPaperNativeOriginalMarkedRelay432

/-! A genuine original scalar gauge/tag marker pushed through the
literal original transition kernel, without assuming a receiver
identity. The original relay_v theorem and conditional density
are used at the same actual city measures and same partition.
Marked integrability remains explicit, and this is not a fermionic
insertion transfer. -/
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

def actualPaperNativeOriginalGaugeMark432(n:Side)(h:Orbit n→ℂ)(V:Orbit n):Phys n→L[ℂ]ℂ:=
  h V • innerSL ℂ (mateK n)

def actualPaperNativeOriginalGaugePush432(h:Orbit N₀→ℂ)(W:Orbit N₁):ℂ:=
  ∫ V:Orbit N₀,h V*(T.density R'.beta W.1 V.1:ℂ) ∂city N₀

theorem actualPaperNativeOriginalGaugeMarkApply432(n:Side)(h:Orbit n→ℂ)(V:Orbit n)(x:Phys n):
    actualPaperNativeOriginalGaugeMark432 n h V x=h V*inner ℂ (mateK n) x:=rfl

theorem actualPaperNativeOriginalGaugeMarkRelayRead432
    (E:RelayZ R P A R' A' G T q d Q)(h:Orbit N₀→ℂ)(W:Orbit N₁):
    (∫ V:Orbit N₀,actualPaperNativeOriginalGaugeMark432 N₀ h V
      (integrated P A R' A' G T q d Q V W) ∂city N₀)=
      actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h) W
        (denZ R' P A' W):=by
  rw [actualPaperNativeOriginalGaugeMarkApply432]
  unfold actualPaperNativeOriginalGaugePush432
  rw [←integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro V
  change actualPaperNativeOriginalGaugeMark432 N₀ h V
    (integrated P A R' A' G T q d Q V W) =
      h V * (T.density R'.beta W.1 V.1:ℂ) * inner ℂ (mateK N₁) (denZ R' P A' W)
  rw [actualPaperNativeOriginalGaugeMarkApply432]
  have hv:=Scree.relay_v E V W
  change inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q V W)=
    T.density R'.beta W.1 V.1 • inner ℂ (mateK N₁) (denZ R' P A' W) at hv
  rw [hv,Complex.real_smul,mul_assoc]

theorem actualPaperNativeOriginalGaugeMarkRelayNormalized432
    (E:RelayZ R P A R' A' G T q d Q)(h:Orbit N₀→ℂ)
    (hm:Integrable (fun X:Orbit N₀×Orbit N₁=>actualPaperNativeOriginalGaugeMark432 N₀ h X.1
      (integrated P A R' A' G T q d Q X.1 X.2)) ((city N₀).prod (city N₁))):
    actualPaperNativeOriginalLinearMarked432 R P A (actualPaperNativeOriginalGaugeMark432 N₀ h)/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h))/partitionZ R' P A':=by
  apply actualPaperNativeOriginalMarkedRelayNormalized432 E _ _ hm
  exact Filter.Eventually.of_forall (actualPaperNativeOriginalGaugeMarkRelayRead432 E h)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalGaugeMarkApply432
#print axioms Paper.actualPaperNativeOriginalGaugeMarkRelayRead432
#print axioms Paper.actualPaperNativeOriginalGaugeMarkRelayNormalized432
