-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Covariant
import OctoberPatchGaugeTransport

/-! Retaining arbitrary bond factors and marked tags in the exact October channel. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
variable {G : Gauge} {c f : Side} (S : StepData c f)

private theorem invert_price (x y : G.El) :
    G.price (x⁻¹ * (y⁻¹)⁻¹) = G.price (x * y⁻¹) := by
  rw [← G.price_inv (x * y⁻¹),
    show (x * y⁻¹)⁻¹ = x * (x⁻¹ * (y⁻¹)⁻¹) * x⁻¹ by group, G.price_conj]

/-- Every link can be observed with its own scalar function of the relative price. -/
theorem observed_price_pull (s : Signed) (b : Site c) (Y Q : Config G c)
    (F : Edge (Site c) → ℝ → ℝ) :
    (∏ e, F (sendEdge s b e) (G.price (pull s b Y e * (pull s b Q e)⁻¹))) =
      ∏ e, F e (G.price (Y e * (Q e)⁻¹)) := by
  conv_rhs => rw [← Equiv.prod_comp (StepData.sendBonds s b)]
  refine Finset.prod_congr rfl ?_
  rintro ⟨x,i⟩ _
  unfold pull Step.read
  split
  · change F _ (G.price ((Y _)⁻¹ * ((Q _)⁻¹)⁻¹)) = F _ (G.price (Y _ * (Q _)⁻¹))
    rw [invert_price]; rfl
  rfl

theorem recovered_noise_channel (s : Signed) (b : Site c) (β : ℝ) (V Y : Config G c) :
    S.noise β (pull s b V) (pull s b Y) = S.noise β V Y := by
  exact observed_price_pull s b Y V
    (fun _ x => (S.penaltyZ β G)⁻¹ * Real.exp (-β * S.kernel.penalty * x))

/-- The tag mark transforms with its actual joint frame and bond choices. -/
theorem marked_channel (h : S.patch.Branches S.kernel G) (s : Signed) (b : Site c)
    (β : ℝ) (U : Config G f) (V : Config G c) (F : S.Choices → ℝ) :
    (∑ i, F (S.withinChoice s b i) * (S.likelihood (pull s (S.ratio.embed b) U) i *
      S.noise β (S.prediction (pull s (S.ratio.embed b) U) i) (pull s b V))) =
    ∑ i, F i * (S.likelihood U i * S.noise β (S.prediction U i) V) := by
  conv_rhs => rw [← Equiv.sum_comp (S.withinChoice s b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.mass_channel h, S.prediction_channel h, recovered_noise_channel]

theorem recovered_channel (h : S.patch.Branches S.kernel G) (s : Signed) (b : Site c)
    (β : ℝ) (U : Config G f) (V : Config G c) :
    S.density β (pull s (S.ratio.embed b) U) (pull s b V) = S.density β U V := by
  simpa only [StepData.density, one_mul] using marked_channel S h s b β U V (fun _ => 1)

theorem recovered_blocks_go (A : Calendar G) (h : ∀ P : Patch, P.Branches A.kernel G) (m p : ℕ) :
    A.BlockControl m p := by
  refine ⟨h _, ?_, ?_⟩
  · intro β U V s b
    exact recovered_channel (A.op m p) (h _) s b β U V
  · intro β U V k
    exact recovered_covary (A.op m p) (h _) k β U V

#print axioms recovered_blocks_go
#print axioms observed_price_pull
#print axioms recovered_noise_channel
#print axioms marked_channel
#print axioms recovered_channel
end OctoberRecovery
