import ActualPaperNativeOriginalGaugePushMeas432

/-! The scalar gauge-marker push uses precisely the original StepData.IsKernel. The actual FleetS route supplies this directly by StepData.isKernel, without an all-orbit RelayZ. -/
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


theorem actualPaperNativeGaugeKernelCityMass432
    (K:T.IsKernel R'.beta group)(W:Orbit N₁):
    (∫ V:Orbit N₀,T.density R'.beta W.1 V.1 ∂city N₀)=1:=by
  have hk:=K.integrable W.1
  rw [Scree.city, integral_prod]
  simp only [integral_const,probReal_univ,one_smul,K.total]
  exact hk.comp_fst _

theorem actualPaperNativeGaugeKernelPushBound432
    (K:T.IsKernel R'.beta group)(h:Orbit N₀→ℂ)(C₀:ℝ)
    (hBound:∀V,‖h V‖≤C₀)(W:Orbit N₁):
    ‖actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h W‖≤C₀:=by
  have hk:Integrable (fun V:Orbit N₀=>T.density R'.beta W.1 V.1) (city N₀):=
    (K.integrable W.1).comp_fst _
  unfold actualPaperNativeOriginalGaugePush432
  calc
    _ ≤ ∫ V:Orbit N₀,C₀*T.density R'.beta W.1 V.1 ∂city N₀ := by
      apply norm_integral_le_of_norm_le (hk.const_mul C₀)
      apply Filter.Eventually.of_forall
      intro V
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K.positive W.1 V.1)]
      exact mul_le_mul_of_nonneg_right (hBound V) (K.positive W.1 V.1)
    _ = C₀ := by rw [integral_const_mul,actualPaperNativeGaugeKernelCityMass432 K W,mul_one]

theorem actualPaperNativeGaugeKernelPushMeas432
    (K:T.IsKernel R'.beta group)(h:Orbit N₀→ℂ)(hMeas:Measurable h):
    Measurable (actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h):=by
  let dens:Pane N₁×Pane N₀→ℝ:=fun X=>T.density R'.beta X.1 X.2
  have hden:Measurable dens:=K.meas
  have hm:Measurable (fun W:Orbit N₁=>∫ V:Orbit N₀,
      h V*(dens (W.1,V.1):ℂ) ∂Scree.city N₀):=
    actualPaperNativeGaugePushMeasGeneric432 (Scree.city N₀) h dens hMeas hden
  exact hm

end
end Paper
#print axioms Paper.actualPaperNativeGaugeKernelCityMass432
#print axioms Paper.actualPaperNativeGaugeKernelPushBound432
#print axioms Paper.actualPaperNativeGaugeKernelPushMeas432
