import ActualPaperNativeOriginalGaugePushKernel432

/-! Exact conditional reader on the literal original carrier with only almost-everywhere stove identity. The authentic BaseL/FleetS source can supply its inputs; no all-orbit RelayZ is assumed. -/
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


theorem actualPaperNativeOriginalAEGaugeMarkRelay432
    (ht:Integrable (fun X:Orbit N₀×Orbit N₁=>integrated P A R' A' G T q d Q X.1 X.2)
      ((Scree.city N₀).prod (Scree.city N₁)))
    (hOut:∀ᵐV:Orbit N₀∂Scree.city N₀,Scree.stove P A R' A' G T q d Q V=denZ R P A V)
    (hBeam:∀V:Orbit N₀,∀W:Orbit N₁,
      inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q V W)=
        T.density R'.beta W.1 V.1 • inner ℂ (mateK N₁) (denZ R' P A' W))
    (hBal:partitionZ R P A=partitionZ R' P A')
    (h:Orbit N₀→ℂ)(C₀:ℝ)(hMeas:Measurable h)(hBound:∀V,‖h V‖≤C₀):
    actualPaperNativeOriginalLinearMarked432 R P A (actualPaperNativeOriginalGaugeMark432 N₀ h)/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A'
        (actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h))/
        partitionZ R' P A':=by
  have hf:Integrable (fun X:Orbit N₀×Orbit N₁=>inner ℂ (mateK N₀)
      (integrated P A R' A' G T q d Q X.1 X.2)) ((Scree.city N₀).prod (Scree.city N₁)):=
    (innerSL ℂ (mateK N₀)).integrable_comp ht
  have hm₀:Integrable (fun X:Orbit N₀×Orbit N₁=>h X.1*inner ℂ (mateK N₀)
      (integrated P A R' A' G T q d Q X.1 X.2)) ((Scree.city N₀).prod (Scree.city N₁)):=
    hf.bdd_mul (hMeas.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X=>hBound X.1)
  have hm:Integrable (fun X:Orbit N₀×Orbit N₁=>actualPaperNativeOriginalGaugeMark432 N₀ h X.1
      (integrated P A R' A' G T q d Q X.1 X.2)) ((Scree.city N₀).prod (Scree.city N₁)):=by
    simpa only [actualPaperNativeOriginalGaugeMarkApply432] using hm₀
  have hprod:actualPaperNativeOriginalLinearMarked432 R P A (actualPaperNativeOriginalGaugeMark432 N₀ h)=
      ∫ X:Orbit N₀×Orbit N₁,actualPaperNativeOriginalGaugeMark432 N₀ h X.1
        (integrated P A R' A' G T q d Q X.1 X.2)
        ∂((Scree.city N₀).prod (Scree.city N₁)):=by
    unfold actualPaperNativeOriginalLinearMarked432
    rw [integral_prod _ hm]
    apply integral_congr_ae
    filter_upwards [ht.prod_right_ae,hOut] with V hV hGood
    rw [←hGood]
    unfold Scree.stove
    exact ((actualPaperNativeOriginalGaugeMark432 N₀ h V).integral_comp_comm hV).symm
  have hRead:∀W:Orbit N₁,
      (∫ V:Orbit N₀,actualPaperNativeOriginalGaugeMark432 N₀ h V
        (integrated P A R' A' G T q d Q V W) ∂Scree.city N₀)=
      actualPaperNativeOriginalGaugeMark432 N₁ (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h) W
        (denZ R' P A' W):=by
    intro W
    rw [actualPaperNativeOriginalGaugeMarkApply432]
    unfold actualPaperNativeOriginalGaugePush432
    rw [←integral_mul_const]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro V
    change actualPaperNativeOriginalGaugeMark432 N₀ h V
      (integrated P A R' A' G T q d Q V W)=
      h V*(T.density R'.beta W.1 V.1:ℂ)*inner ℂ (mateK N₁) (denZ R' P A' W)
    rw [actualPaperNativeOriginalGaugeMarkApply432]
    rw [hBeam V W,Complex.real_smul,mul_assoc]
  rw [hprod,hBal,integral_prod_symm _ hm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall hRead)

end
end Paper
#print axioms Paper.actualPaperNativeOriginalAEGaugeMarkRelay432
