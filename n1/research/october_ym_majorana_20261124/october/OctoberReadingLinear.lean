-- SPDX-License-Identifier: Apache-2.0
import OctoberReadingMetric
import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.FullVolume.Urns
open YM.UVExtension YM.UVExtension.Tabernacle YM.AnalyticBridge.VerifiedReset
open Filter UniformSpace
open scoped Topology ContDiff Matrix.Norms.Frobenius
variable {G : Gauge} {n : Side} {P : Price G n}

private theorem regular_reading (f : Show P) :
    (ChimeE G P.p n).MeasureP (sheetE P.p (Show.peek f).val) (‖f‖ * P.b) :=
  (Above.floorE P.p f.proper).2 (((Show.budget f ‖f‖).mp le_rfl).2.2.1)

private theorem forced_reading (f : Show P) :
    (ChimeK G P.p n).MeasureP (sheetK P.p (Show.peek f).val) (‖f‖ * P.k) :=
  (Above.floorK P.p f.proper).2 (((Show.budget f ‖f‖).mp le_rfl).2.2.2)

private theorem reading_sub (f g : Show P) :
    tuning P.p P.b P.k (Show.peek (f-g)).val =
    tuning P.p P.b P.k (Show.peek f).val - tuning P.p P.b P.k (Show.peek g).val := by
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
  unfold tuning
  rw [regular,forced,smul_sub,smul_sub]
  rfl

private theorem reading_smul (c : ℝ) (f : Show P) :
    tuning P.p P.b P.k (Show.peek (c • f)).val = c • tuning P.p P.b P.k (Show.peek f).val := by
  have regular : tuningE P.p (Show.peek (c • f)).val = c • tuningE P.p (Show.peek f).val := by
    refine scalePrint _ _ _ c (fun i k => ?_) ⟨_,regular_reading (c • f)⟩ ⟨_,regular_reading f⟩
    let t : Concert.Tap P.p G (f.proper.reg i).site (f.proper.reg i).support := k
    exact WilsonStartup.Start.left_mult c t.poll t.view
  have forced : tuningK P.p (Show.peek (c • f)).val = c • tuningK P.p (Show.peek f).val :=
    scalePrint _ _ _ c (fun _ _ => rfl) ⟨_,forced_reading (c • f)⟩ ⟨_,forced_reading f⟩
  unfold tuning
  rw [regular,forced,smul_comm _ c,smul_comm P.k⁻¹ c]
  rfl

private def finiteReadings (P : Price G n) : Show P →L[ℝ] Readings G P.p n :=
  LinearMap.mkContinuous
    ({ toFun := fun f => tuning P.p P.b P.k (Show.peek f).val
       map_add' := by
         intro f g
         rw [← sub_neg_eq_add,reading_sub,← neg_one_smul ℝ g,reading_smul]
         simp
       map_smul' := reading_smul } : Show P →ₗ[ℝ] Readings G P.p n)
    1 (fun f => by rw [one_mul]; exact (tuning_norm f).le)

/-- The real continuous linear reading map on the complete space used by the
    funded analytic beams. -/
def completedReadings (P : Price G n) : Completion (Show P) →L[ℝ] Readings G P.p n :=
  (finiteReadings P).extend (Completion.toComplL : Show P →L[ℝ] Completion (Show P))

theorem completedReadings_coe (f : Show P) :
    completedReadings P (f : Completion (Show P)) = tuning P.p P.b P.k (Show.peek f).val := by
  let ι := (Completion.toComplL : Show P →L[ℝ] Completion (Show P))
  have dense : DenseRange ι := Completion.denseRange_coe
  have iso : Isometry ι := Completion.coe_isometry
  exact (finiteReadings P).extend_eq dense iso.isUniformInducing f

theorem completedReadings_norm (x : Completion (Show P)) : ‖completedReadings P x‖ = ‖x‖ := by
  refine Completion.induction_on (p := fun y : Completion (Show P) =>
    ‖completedReadings P y‖ = ‖y‖) x
    (isClosed_eq (completedReadings P).continuous.norm continuous_norm) ?_
  intro f
  rw [completedReadings_coe,tuning_norm,Completion.norm_coe]

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.completedReadings_coe
#print axioms OctoberRecovery.Sharp.completedReadings_norm
