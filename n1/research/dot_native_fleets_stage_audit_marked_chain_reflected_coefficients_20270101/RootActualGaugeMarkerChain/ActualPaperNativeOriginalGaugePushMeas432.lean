import ActualPaperNativeOriginalGaugePushBound432

/-! The original scalar gauge marker push is a contraction and measurable, on the same normalized positive RelayZ kernel. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2048
theorem actualPaperNativeGaugePushMeasGeneric432
    {α β γ δ:Type*}[MeasurableSpace α][MeasurableSpace β][MeasurableSpace γ][MeasurableSpace δ]
    (μ:Measure (α×β))[SFinite μ](h:α×β→ℂ)(dens:γ×α→ℝ)
    (hh:Measurable h)(hd:Measurable dens):
    Measurable (fun W:γ×δ=>∫ V:α×β,h V*(dens (W.1,V.1):ℂ) ∂μ):=by
  have h1:Measurable (fun X:(α×β)×(γ×δ)=>X.2.1):=measurable_fst.comp measurable_snd
  have h2:Measurable (fun X:(α×β)×(γ×δ)=>X.1.1):=measurable_fst.comp measurable_fst
  have hp:Measurable (fun X:(α×β)×(γ×δ)=>h X.1*(dens (X.2.1,X.1.1):ℂ)):=
    (hh.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp (hd.comp (h1.prodMk h2)))
  exact (hp.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable

variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {R:GramM (Scree.mid m B)}{P:Grasp Y B e}{A:Loom (Scree.mid m B)}
variable {R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B


theorem actualPaperNativeOriginalGaugePushMeas432
    (E:RelayZ R P A R' A' G T q d Q)(h:Orbit N₀→ℂ)(hMeas:Measurable h):
    Measurable (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h):=by
  let dens:Pane N₁×Pane N₀→ℝ:=fun X=>T.density R'.beta X.1 X.2
  have hden:Measurable dens:=E.pays.meas
  have hm:Measurable (fun W:Orbit N₁=>∫ V:Orbit N₀,
      h V*(dens (W.1,V.1):ℂ) ∂Scree.city N₀):=
    actualPaperNativeGaugePushMeasGeneric432 (Scree.city N₀) h dens hMeas hden
  exact hm

end
end Paper
#print axioms Paper.actualPaperNativeOriginalGaugePushMeas432
