-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Table.Tabs
import YM.UVExtension.Tabernacle.Sway

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.FullVolume.Urns
open YM.UVExtension YM.UVExtension.Tabernacle YM.AnalyticBridge.VerifiedReset
open scoped Topology ContDiff Matrix.Norms.Frobenius

section prices
variable {G : Gauge} {n : Side} {P : Price G n}

private theorem regular_reading (f : Show P) :
    (ChimeE G P.p n).MeasureP (sheetE P.p (Show.peek f).val) (‖f‖ * P.b) :=
  (Above.floorE P.p f.proper).2 (((Show.budget f ‖f‖).mp le_rfl).2.2.1)

private theorem forced_reading (f : Show P) :
    (ChimeK G P.p n).MeasureP (sheetK P.p (Show.peek f).val) (‖f‖ * P.k) :=
  (Above.floorK P.p f.proper).2 (((Show.budget f ‖f‖).mp le_rfl).2.2.2)

/-- The actual regular and forced prices give exactly the supremum norm of the
    two normalized readings, even when the raw representative has no chosen moves. -/
theorem tuning_norm (f : Show P) :
    ‖tuning P.p P.b P.k (Show.peek f).val‖ = ‖f‖ := by
  have e := regular_reading f
  have k := forced_reading f
  have scaled (a : ℝ) : ‖tuning P.p P.b P.k (Show.peek f).val‖ ≤ a ↔
      ‖tuningE P.p (Show.peek f).val‖ ≤ a * P.b ∧
      ‖tuningK P.p (Show.peek f).val‖ ≤ a * P.k := by
    unfold tuning
    simp only [Prod.norm_def, norm_smul, norm_inv, Real.norm_of_nonneg P.b0.le,
      Real.norm_of_nonneg P.k0.le, max_le_iff, inv_mul_le_iff₀ P.b0,
      inv_mul_le_iff₀ P.k0, mul_comm P.b a, mul_comm P.k a]
  apply le_antisymm
  · exact (scaled _).2 ⟨ticks _ e (mul_nonneg (norm_nonneg _) P.b0.le),
      ticks _ k (mul_nonneg (norm_nonneg _) P.k0.le)⟩
  have h := (scaled _).1 le_rfl
  have cash := (Show.budget f ‖f‖).1 le_rfl
  exact (Show.budget f _).2 ⟨cash.1,cash.2.1,
    (Above.floorE P.p f.proper).1 (paper _ ⟨_,e⟩ h.1),
    (Above.floorK P.p f.proper).1 (paper _ ⟨_,k⟩ h.2)⟩

/-- Pricing uses the original common register on both sides of a difference. -/
theorem tuning_distance (f g : Show P) :
    dist (tuning P.p P.b P.k (Show.peek f).val) (tuning P.p P.b P.k (Show.peek g).val)
      = dist f g := by
  have regular : tuningE P.p (Show.peek (f-g)).val =
      tuningE P.p (Show.peek f).val - tuningE P.p (Show.peek g).val := by
    refine subPrint _ _ _ _ (fun i k => ?_) ⟨_,regular_reading (f-g)⟩
      ⟨_,regular_reading f⟩ ⟨_,regular_reading g⟩
    let t : Concert.Tap P.p G (f.proper.reg i).site (f.proper.reg i).support := k
    exact left_sub ((((Show.budget f _).1 le_rfl).1.smooth i).smooth t.view t.live)
      ((((Show.budget g _).1 le_rfl).1.smooth i).smooth t.view t.live) t.card
  have forced : tuningK P.p (Show.peek (f-g)).val =
      tuningK P.p (Show.peek f).val - tuningK P.p (Show.peek g).val :=
    subPrint _ _ _ _ (fun _ _ => rfl) ⟨_,forced_reading (f-g)⟩
      ⟨_,forced_reading f⟩ ⟨_,forced_reading g⟩
  have sub : tuning P.p P.b P.k (Show.peek (f-g)).val =
      tuning P.p P.b P.k (Show.peek f).val - tuning P.p P.b P.k (Show.peek g).val := by
    unfold tuning
    rw [regular,forced,smul_sub,smul_sub]
    rfl
  rw [dist_eq_norm,dist_eq_norm,← sub,tuning_norm]

end prices

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.tuning_norm
#print axioms OctoberRecovery.Sharp.tuning_distance
