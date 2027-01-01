import ActualPaperNativeOriginalBoundedGaugeMarkedRelay432

/-! The original scalar gauge marker push is a contraction and measurable, on the same normalized positive RelayZ kernel. -/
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


theorem actualPaperNativeOriginalGaugeCityMass432
    (E:RelayZ R P A R' A' G T q d Q)(W:Orbit N₁):
    (∫ V:Orbit N₀,T.density R'.beta W.1 V.1 ∂city N₀)=1:=by
  have hk:=E.pays.integrable W.1
  rw [Scree.city, integral_prod]
  simp only [integral_const,probReal_univ,one_smul,E.pays.total]
  exact hk.comp_fst _

theorem actualPaperNativeOriginalGaugePushBound432
    (E:RelayZ R P A R' A' G T q d Q)(h:Orbit N₀→ℂ)(C₀:ℝ)
    (hBound:∀V,‖h V‖≤C₀)(W:Orbit N₁):
    ‖actualPaperNativeOriginalGaugePush432 (R':=R') (T:=T) h W‖≤C₀:=by
  have hk:Integrable (fun V:Orbit N₀=>T.density R'.beta W.1 V.1) (city N₀):=
    (E.pays.integrable W.1).comp_fst _
  unfold actualPaperNativeOriginalGaugePush432
  calc
    _ ≤ ∫ V:Orbit N₀,C₀*T.density R'.beta W.1 V.1 ∂city N₀ := by
      apply norm_integral_le_of_norm_le (hk.const_mul C₀)
      apply Filter.Eventually.of_forall
      intro V
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (E.pays.positive W.1 V.1)]
      exact mul_le_mul_of_nonneg_right (hBound V) (E.pays.positive W.1 V.1)
    _ = C₀ := by rw [integral_const_mul,actualPaperNativeOriginalGaugeCityMass432 E W,mul_one]

end
end Paper
#print axioms Paper.actualPaperNativeOriginalGaugeCityMass432
#print axioms Paper.actualPaperNativeOriginalGaugePushBound432
