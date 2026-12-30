import Recon.Proof.HeatCalculus

/-! # The node `HeatFlow`: `u z = e^{izH} v` is the operator of `Heat.flow`, applied to `v` -/

noncomputable section

open scoped InnerProductSpace
open Complex GoT GoT.Theory LatticeDag.FieldNodes

namespace Recon

/-- **The node `HeatFlow`.** -/
theorem heatFlow : HeatFlow := by
  intro H _ _ _ U sp κ hκ v
  refine ⟨fun z => Band.smear U (Heat.flow κ z) v, fun z hz => ?_, fun t σ _ => ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ H v).differentiableAt.comp z (Heat.flow_deriv U sp hκ hz).differentiableAt).differentiableWithinAt
  · simp only [Heat.flow_apply]; simp

example : HeatFlow := heatFlow

end Recon
