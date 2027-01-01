import ActualPaperNativeOriginalAEGaugeMarkedRelay432

/-! The original actual AE stove identity, integrated carrier and literal beam kernel imply the original partition balance. The normalized bounded scalar read uses exactly these sources and the original IsKernel, no independent hBal. -/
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


theorem actualPaperNativeOriginalAEBalance432
    (K:T.IsKernel R'.beta group)
    (ht:Integrable (fun X:Orbit N₀×Orbit N₁=>integrated P A R' A' G T q d Q X.1 X.2)
      ((Scree.city N₀).prod (Scree.city N₁)))
    (hOut:∀ᵐV:Orbit N₀∂Scree.city N₀,Scree.stove P A R' A' G T q d Q V=denZ R P A V)
    (hBeam:∀V:Orbit N₀,∀W:Orbit N₁,
      inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q V W)=
        T.density R'.beta W.1 V.1 • inner ℂ (mateK N₁) (denZ R' P A' W))
:
    partitionZ R P A=partitionZ R' P A':=by
  have hf:Integrable (fun X:Orbit N₀×Orbit N₁=>inner ℂ (mateK N₀)
      (integrated P A R' A' G T q d Q X.1 X.2)) ((Scree.city N₀).prod (Scree.city N₁)):=
    (innerSL ℂ (mateK N₀)).integrable_comp ht
  have hprod:partitionZ R P A=
      ∫ X:Orbit N₀×Orbit N₁,inner ℂ (mateK N₀)
        (integrated P A R' A' G T q d Q X.1 X.2)
        ∂((Scree.city N₀).prod (Scree.city N₁)):=by
    unfold partitionZ
    rw [integral_prod _ hf]
    apply integral_congr_ae
    filter_upwards [ht.prod_right_ae,hOut] with V hV hGood
    rw [←hGood]
    unfold Scree.stove
    exact ((innerSL ℂ (mateK N₀)).integral_comp_comm hV).symm
  rw [hprod,integral_prod_symm _ hf]
  unfold partitionZ
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro W
  change (∫ V:Orbit N₀,inner ℂ (mateK N₀)
      (integrated P A R' A' G T q d Q V W) ∂Scree.city N₀)=
    inner ℂ (mateK N₁) (denZ R' P A' W)
  simp_rw [hBeam]
  rw [integral_smul_const, actualPaperNativeGaugeKernelCityMass432 K W,one_smul]

theorem actualPaperNativeOriginalAEGaugeMarkRelayFromKernel432
    (K:T.IsKernel R'.beta group)
    (ht:Integrable (fun X:Orbit N₀×Orbit N₁=>integrated P A R' A' G T q d Q X.1 X.2)
      ((Scree.city N₀).prod (Scree.city N₁)))
    (hOut:∀ᵐV:Orbit N₀∂Scree.city N₀,Scree.stove P A R' A' G T q d Q V=denZ R P A V)
    (hBeam:∀V:Orbit N₀,∀W:Orbit N₁,
      inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q V W)=
        T.density R'.beta W.1 V.1 • inner ℂ (mateK N₁) (denZ R' P A' W))
    (h:Orbit N₀→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    actualPaperNativeOriginalLinearMarked432 R P A (actualPaperNativeOriginalGaugeMark432 N₀ h)/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h))/
        partitionZ R' P A':=
  actualPaperNativeOriginalAEGaugeMarkRelay432 ht hOut hBeam
    (actualPaperNativeOriginalAEBalance432 K ht hOut hBeam) h C₀ hMeas hBound

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAEBalance432
#print axioms Paper.actualPaperNativeOriginalAEGaugeMarkRelayFromKernel432
