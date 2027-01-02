import ActualPaperNativeOriginalConditionalReader432
/-! Actual conditional reader operator norm and integral envelope.
The pointwise pricing is for the literal integrated forest operator
and actual fine reader, not just its value on denZ. A finite fixed
geometry does not imply uniform before-level budgets. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
variable {m C B:Side}{j:ℕ}
variable {A:Loom (Scree.mid m B)}{R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B

theorem actualPaperNativeOriginalConditionalReaderNorm432
    (f:Orbit N₀→Phys N₀→L[ℂ]ℂ)(W:Orbit N₁)
    (b:Orbit N₀→ℝ)(hb:Integrable b (city N₀))
    (hf:∀ᵐ V:Orbit N₀ ∂city N₀,
      ‖f V‖*‖actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W‖≤b V)
    (hm:AEStronglyMeasurable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀)):
    Integrable (fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)) (city N₀) ∧
    ‖actualPaperNativeOriginalConditionalReader432 (j:=j) A R' A' G T q d Q f W‖≤∫V,b V ∂city N₀:=by
  let F:=fun V:Orbit N₀=>(f V).comp
      (actualPaperNativeOriginalIntegratedCLM432 (j:=j) A R' A' G T q d Q V W)
  have hF:∀ᵐV:Orbit N₀ ∂city N₀,‖F V‖≤b V:=by
    filter_upwards [hf] with V hV
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hV
  have hI:Integrable F (city N₀):=hb.mono' hm hF
  refine ⟨hI,?_⟩
  unfold actualPaperNativeOriginalConditionalReader432
  exact (norm_integral_le_integral_norm F).trans (integral_mono_ae hI.norm hb hF)
end
end Paper
#print axioms Paper.actualPaperNativeOriginalConditionalReaderNorm432
