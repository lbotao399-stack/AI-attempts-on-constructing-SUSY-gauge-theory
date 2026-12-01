-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Predict

/-! Individual factor identities before summing frame and bond choices. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

variable {G : Gauge} {c f : Side} (S : StepData c f) (h : S.patch.Branches S.kernel G)

include h

theorem site_factor (s : Signed) (b : Site c) (U : Config G f) (t : S.SitesChoice)
    (x : Site c) :
    S.patch.frameMass S.kernel
      (expandAt (S.ratio.embed x) (pull s (S.ratio.embed b) U)) (t x) =
    S.patch.frameMass S.kernel (expandAt (S.ratio.embed (affine s b x)) U)
      (S.withinSites s b t (affine s b x)) := by
  rw [S.port_site, expandAt_pull, S.port]
  exact (S.patch.frames_channel h ..).1

theorem bond_factors (s : Signed) (b : Site c) (U : Config G f) (t : S.Choices)
    (x : Site c) (i : Axis) :
    let X := S.connector (pull s (S.ratio.embed b) U) t.1 (x,i)
    let Y := S.connector U (S.withinSites s b t.1) (sendEdge s b (x,i))
    let v := S.withinBond s b t.2 (sendEdge s b (x,i))
    S.patch.predictorMass S.kernel X (t.2 (x,i)) = S.patch.predictorMass S.kernel Y v ∧
    S.patch.predict S.kernel X (t.2 (x,i)) =
      if s.flip i then (S.patch.predict S.kernel Y v)⁻¹ else S.patch.predict S.kernel Y v := by
  dsimp only
  rw [S.port_bond]
  cases he : s.flip i with
  | false =>
    rw [S.positive h _ _ _ _ _ _ he]
    simpa using S.patch.bond_pull (h := h) s
      (S.connector U (S.withinSites s b t.1) (sendEdge s b (x,i))) (t.2 (x,i))
  | true =>
    rw [S.negative h _ _ _ _ _ _ he]
    simpa using S.patch.bond_inv (h := h) s
      (S.connector U (S.withinSites s b t.1) (sendEdge s b (x,i))) (t.2 (x,i))

theorem recovered_prediction_channel (s : Signed) (b : Site c) (U : Config G f)
    (t : S.Choices) :
    S.prediction (pull s (S.ratio.embed b) U) t =
      pull s b (S.prediction U (S.withinChoice s b t)) := by
  funext ⟨x,i⟩
  conv_rhs => unfold pull Step.read
  change S.patch.predict S.kernel
    (S.connector (pull s (S.ratio.embed b) U) t.1 (x,i)) (t.2 (x,i)) =
    if ((posDir i).rotate s).neg then (S.patch.predict S.kernel
      (S.connector U (S.withinSites s b t.1) (sendEdge s b (x,i)))
      (S.withinBond s b t.2 (sendEdge s b (x,i))))⁻¹ else S.patch.predict S.kernel
      (S.connector U (S.withinSites s b t.1) (sendEdge s b (x,i)))
      (S.withinBond s b t.2 (sendEdge s b (x,i)))
  rw [show ((posDir i).rotate s).neg = s.flip i by simp [posDir, Step.rotate]]
  exact (bond_factors S h s b U t x i).2

theorem recovered_mass_channel (s : Signed) (b : Site c) (U : Config G f) (t : S.Choices) :
    S.likelihood (pull s (S.ratio.embed b) U) t = S.likelihood U (S.withinChoice s b t) := by
  unfold StepData.likelihood
  apply congr_arg₂
  · conv_rhs => rw [← Equiv.prod_comp (StepData.sendSites s b)]
    exact Finset.prod_congr rfl fun x _ => site_factor S h s b U t.1 x
  · conv_rhs => rw [← Equiv.prod_comp (StepData.sendBonds s b)]
    exact Finset.prod_congr rfl fun e _ => (bond_factors S h s b U t e.1 e.2).1

#print axioms site_factor
#print axioms bond_factors
#print axioms recovered_prediction_channel
#print axioms recovered_mass_channel
end OctoberRecovery
