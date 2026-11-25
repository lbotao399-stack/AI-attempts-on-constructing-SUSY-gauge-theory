-- SPDX-License-Identifier: Apache-2.0
import OctoberReadingMetric
import YM.FullVolume.Glide.Vac
import YM.UVExtension.Limits

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.FullVolume.Urns YM.UVExtension YM.UVExtension.Tabernacle
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open Filter UniformSpace
open scoped Topology

/-- For every sequence of accepted trials at a fixed period, convergence of
    the level-zero coupling implies convergence of both normalized activity
    readings and the inverse coupling at each fixed level. -/
theorem winter_trial_readings {G : Gauge} {R : Run G} {T : Campaign R}
    (curves : T.Winter) (m p : ℕ) (Z : ∀ N, Muse.Contest N p T.L) (b : ℝ)
    (hb : Tendsto (fun N => (Z N).bonusB) atTop (𝓝 b)) :
    let I := Pass.stageP R.alloy.B.a m p
    Arrives (fun N => tuning I.p I.b I.k ((Z N |>.trail m).activities.E,
      (Z N |>.trail m).activities.K)) ∧ Arrives (fun N => (Z N |>.trail m).beta) := by
  intro I
  obtain ⟨u,v,hu,hv⟩ := curves.convergence p Z b hb m
  refine ⟨cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_),u,hu⟩
  intro ε hε
  obtain ⟨q,hq⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq ε hε
  refine ⟨max m q, fun N hN M hM => ?_⟩
  obtain ⟨_,f,hf,tf⟩ := curves.alignment p N (Z N) m ((le_max_left ..).trans hN)
  obtain ⟨_,g,hg,tg⟩ := curves.alignment p M (Z M) m ((le_max_left ..).trans hM)
  have hfg : dist (f : Show I) g < ε := Completion.dist_eq f g ▸ by
    rw [tf,tg]
    exact hq N ((le_max_right ..).trans hN) M ((le_max_right ..).trans hM)
  have identity (N : ℕ) (f : Show I) (hf : f.proper = (Z N |>.trail m).activities) :
      tuning I.p I.b I.k ((Z N |>.trail m).activities.E,(Z N |>.trail m).activities.K) =
        tuning I.p I.b I.k (Show.peek f).val := by
    rw [← hf]
    rfl
  change dist (tuning I.p I.b I.k ((Z N |>.trail m).activities.E,(Z N |>.trail m).activities.K))
    (tuning I.p I.b I.k ((Z M |>.trail m).activities.E,(Z M |>.trail m).activities.K)) < ε
  rw [identity N f hf,identity M g hg,tuning_distance]
  exact hfg

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.winter_trial_readings
